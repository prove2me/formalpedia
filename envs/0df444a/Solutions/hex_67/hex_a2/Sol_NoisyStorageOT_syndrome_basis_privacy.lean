-- Prove2me | solution 1 for NoisyStorageOT.syndrome_basis_privacy
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:17:51.64664+00:00
-- url     : https://prove2.me/submissions/842f1df1-ee48-43df-991f-28901e4de00a

import Theorems.hex_36.hex_f1.Thm_NoisyStorageOT_lemma_1
import Definitions.hex_81.hex_a0.Def_NoisyStorageOT_Protocol2
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

open Matrix NoisyStorageOT
open scoped MatrixOrder Kronecker ComplexOrder
noncomputable section

private theorem tr_sub {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℂ) (e : J ≃ I) :
    WildeQIT.traceNorm (A.submatrix e e) = WildeQIT.traceNorm A := by
  let B := CFC.sqrt (Aᴴ*A)
  have pos : 0 ≤ B := CFC.sqrt_nonneg _
  have h : CFC.sqrt ((A.submatrix e e)ᴴ * A.submatrix e e) = B.submatrix e e := by
    apply CFC.sqrt_unique
    · rw [submatrix_mul_equiv,conjTranspose_submatrix,submatrix_mul_equiv]
      exact congrArg (fun M : Matrix I I ℂ => M.submatrix e e)
        (CFC.sqrt_mul_sqrt_self (Aᴴ*A) (posSemidef_conjTranspose_mul_self A).nonneg)
    · exact (pos.posSemidef.submatrix _).nonneg
  simp only [WildeQIT.traceNorm,h]
  exact congrArg Complex.re (e.sum_comp (fun i => B i i))

-- The positive square root of a block diagonal Gram matrix is computed block by block.
private theorem tr_blocks {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    (A : T → Matrix I I ℂ) :
    WildeQIT.traceNorm (blockDiagonal A) = ∑ t, WildeQIT.traceNorm (A t) := by
  let B t := CFC.sqrt ((A t)ᴴ*A t)
  let C t := CFC.sqrt (B t)
  have pos t : 0 ≤ B t := CFC.sqrt_nonneg _
  have cpos t : 0 ≤ C t := CFC.sqrt_nonneg _
  have gram : (blockDiagonal C)ᴴ * blockDiagonal C = blockDiagonal B := by
    rw [blockDiagonal_conjTranspose,← blockDiagonal_mul]
    congr 1
    funext t
    rw [(cpos t).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (pos t)
  have h : CFC.sqrt ((blockDiagonal A)ᴴ * blockDiagonal A) = blockDiagonal B := by
    apply CFC.sqrt_unique
    · rw [blockDiagonal_conjTranspose,← blockDiagonal_mul,← blockDiagonal_mul]
      congr 1
      funext t
      exact CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self _).nonneg
    · rw [← gram]
      exact (posSemidef_conjTranspose_mul_self _).nonneg
  simp only [WildeQIT.traceNorm,h,trace_blockDiagonal, Complex.re_sum]
  rfl

private theorem tr_scale {I : Type} [Fintype I] [DecidableEq I]
    (p : ℝ) (hp : 0 ≤ p) (A : Matrix I I ℂ) :
    WildeQIT.traceNorm ((p:ℂ) • A) = p * WildeQIT.traceNorm A := by
  change (CFC.abs ((p:ℂ) • A)).trace.re = p * (CFC.abs A).trace.re
  rw [CFC.abs_smul, Matrix.trace_smul]
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]


private def deviation {X I : Type} [Fintype X] [DecidableEq X] (σ : X → Matrix I I ℂ) :
    Matrix (X × I) (X × I) ℂ :=
  (((Fintype.card X : ℂ)⁻¹) • (1 : Matrix X X ℂ)) ⊗ₖ marginalE σ - cqOperator σ

private theorem dev_entry {X I : Type} [Fintype X] [DecidableEq X] (σ : X → Matrix I I ℂ)
    (x y : X) (i j : I) :
    deviation σ (x,i) (y,j) = if x = y then
      (Fintype.card X : ℂ)⁻¹ * (∑ a, σ a i j) - σ x i j else 0 := by
  by_cases h : x = y <;>
    simp [deviation,marginalE,cqOperator, Matrix.kroneckerMap_apply,
      h, Matrix.sum_apply]

-- Reading a public flag gives a direct sum. Move the flag outside the joint secret and side register before taking the norm.
private theorem dist_blocks {X I J T : Type} [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
    (e : I ≃ J × T) (p : ℝ) (hp : 0 ≤ p)
    (σ : X → Matrix I I ℂ) (τ : T → X → Matrix J J ℂ)
    (h : ∀ x i j, σ x i j = if (e i).2 = (e j).2 then
        (p:ℂ) * τ (e i).2 x (e i).1 (e j).1 else 0) :
    nonUniformity σ = p * ∑ t, nonUniformity (τ t) := by
  let f : X × I ≃ (X × J) × T :=
    (Equiv.prodCongr (Equiv.refl X) e).trans (Equiv.prodAssoc X J T).symm
  let B (t : T) := (p:ℂ) • deviation (τ t)
  have hd : deviation σ = (blockDiagonal B).submatrix f f := by
    ext ⟨x,i⟩ ⟨y,j⟩
    change deviation σ (x,i) (y,j) = blockDiagonal B ((x,(e i).1),(e i).2) ((y,(e j).1),(e j).2)
    rw [blockDiagonal_apply',dev_entry]
    split_ifs with hxy ht ht
    · simp only [B,Matrix.smul_apply,smul_eq_mul,dev_entry,if_pos hxy,h,if_pos ht,← Finset.mul_sum]
      ring
    · simp [h,ht]
    · simp [B,dev_entry,hxy]
    · rfl
  change (1/2:ℝ)*WildeQIT.traceNorm (deviation σ) = _
  rw [hd,tr_sub,tr_blocks]
  simp only [B,tr_scale p hp,nonUniformity,deviation,← Finset.mul_sum]
  ring

private theorem dist_relabel {X I J : Type} [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (σ : X → Matrix I I ℂ) (τ : X → Matrix J J ℂ)
    (h : ∀ x i j, σ x i j = τ x (e i) (e j)) :
    nonUniformity σ = nonUniformity τ := by
  let f := Equiv.prodCongr (Equiv.refl X) e
  have hd : deviation σ = (deviation τ).submatrix f f := by
    ext ⟨x,i⟩ ⟨y,j⟩
    change deviation σ (x,i) (y,j) = deviation τ (x,e i) (y,e j)
    simp only [dev_entry,h]
  change (1/2:ℝ)*WildeQIT.traceNorm (deviation σ) = (1/2:ℝ)*WildeQIT.traceNorm (deviation τ)
  rw [hd,tr_sub]

private theorem ensemble_entry {W X Y E : Type} [Fintype W] [DecidableEq X] [DecidableEq Y]
    (p : W → ℝ) (v : W → X) (u : W → Y) (ρ : W → Matrix E E ℂ) (x : X) (y z : Y) (i j : E) :
    cqOfEnsemble p v u ρ x (y,i) (z,j) =
      if y = z then ∑ w, if v w = x ∧ u w = y then (p w : ℂ) * ρ w i j else 0 else 0 := by
  classical
  simp only [cqOfEnsemble,Matrix.sum_apply]
  split_ifs with hy
  · subst z
    apply Finset.sum_congr rfl
    intro w _
    by_cases hv : v w = x <;> by_cases hu : u w = y <;>
      simp_all [cproj,Matrix.kroneckerMap_apply]; grind
  · apply Finset.sum_eq_zero
    intro w _
    by_cases hv : v w = x <;> by_cases hu : y = u w <;>
      simp_all [cproj,Matrix.kroneckerMap_apply]; grind

-- The absolute value of A tensor a positive density operator is |A| tensor that operator.
private theorem norm_tensor_density {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
    [DecidableEq D] (A : Matrix I I ℂ) (ρ : Matrix D D ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.traceNorm (A ⊗ₖ ρ) = WildeQIT.traceNorm A := by
  let B := CFC.sqrt (Aᴴ*A)
  have pos : 0 ≤ B := CFC.sqrt_nonneg _
  have h : CFC.sqrt ((A ⊗ₖ ρ)ᴴ * (A ⊗ₖ ρ)) = B ⊗ₖ ρ := by
    apply CFC.sqrt_unique
    · rw [conjTranspose_kronecker,hρ.1.isHermitian.eq,← mul_kronecker_mul,← mul_kronecker_mul]
      exact congrArg (fun M : Matrix I I ℂ => M ⊗ₖ (ρ*ρ))
        (CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg)
    · exact (pos.posSemidef.kronecker hρ.1).nonneg
  simp only [WildeQIT.traceNorm,h,trace_kronecker,hρ.2,mul_one,B]


private theorem drop_ancilla {𝒳 E D : Type} [Fintype 𝒳] [DecidableEq 𝒳] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] (σ : 𝒳 → Matrix E E ℂ) 
    (ρD : Matrix D D ℂ) (hρD : WildeQIT.IsDensityOperator ρD) :
    nonUniformity (fun x => σ x ⊗ₖ ρD) = nonUniformity σ := by
  let e := (Equiv.prodAssoc 𝒳 E D).symm
  have h : deviation (fun x => σ x ⊗ₖ ρD) = (deviation σ ⊗ₖ ρD).submatrix e e := by
    ext ⟨x,i,k⟩ ⟨y,j,l⟩
    change deviation _ (x,(i,k)) (y,(j,l)) = deviation σ (x,i) (y,j) * ρD k l
    simp only [dev_entry, Matrix.kroneckerMap_apply]
    split_ifs
    · rw [← Finset.sum_mul]
      ring
    · simp
  change (1/2:ℝ) * WildeQIT.traceNorm (deviation _) = (1/2:ℝ) * WildeQIT.traceNorm (deviation σ)
  rw [h,tr_sub,norm_tensor_density _ _ hρD]



private theorem gram {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (h : A.PosSemidef) : ∃ B, Bᴴ * B = A := by
  let B := CFC.sqrt A
  have hb : 0 ≤ B := CFC.sqrt_nonneg _
  exact ⟨B, by rw [hb.posSemidef.isHermitian.eq]; exact CFC.sqrt_mul_sqrt_self A h.nonneg⟩

private theorem dual_bound {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (A : X → Matrix I I ℂ) (Y : Matrix I I ℂ) (hY : ∀ x, (Y - A x).PosSemidef)
    (M : X → Matrix I I ℂ) (hM : IsPOVM M) :
    ∑ x, (M x * A x).trace.re ≤ Y.trace.re := by
  have point (x : X) : (M x * A x).trace.re ≤ (M x * Y).trace.re := by
    obtain ⟨B,hB⟩ := gram (hM.1 x)
    have h := (RCLike.nonneg_iff.mp (((hY x).mul_mul_conjTranspose_same B).trace_nonneg)).1
    change 0 ≤ (B * (Y-A x) * Bᴴ).trace.re at h
    rw [trace_mul_cycle, hB, Matrix.mul_sub, trace_sub, Complex.sub_re] at h
    linarith
  calc
    _ ≤ ∑ x, (M x * Y).trace.re := Finset.sum_le_sum fun x _ => point x
    _ = _ := by rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hM.2, one_mul]

private theorem optimal_guess {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (A : X → Matrix I I ℂ) (Y : Matrix I I ℂ) (hY : ∀ x, (Y - A x).PosSemidef)
    (M : X → Matrix I I ℂ) (hM : IsPOVM M) (he : ∑ x, M x * A x = Y) :
    guessProb A = Y.trace.re := by
  have hit : ∑ x, (M x * A x).trace.re = Y.trace.re := by
    rw [← Complex.re_sum,← trace_sum,he]
  apply IsGreatest.csSup_eq
  exact ⟨⟨M,hM,hit.symm⟩,fun _ ⟨N,hN,e⟩ => e.trans_le (dual_bound A Y hY N hN)⟩

-- Diagonalize the difference of the two blocks. The winning measurement chooses
-- the first block on the nonnegative spectrum and the second on its complement.
private theorem binary_pair {I : Type} [Fintype I] [DecidableEq I]
    (A : Bool → Matrix I I ℂ) (hA : ∀ b, (A b).PosSemidef) :
    ∃ (M : Bool → Matrix I I ℂ) (Y : Matrix I I ℂ),
      IsPOVM M ∧ (∀ b, (Y - A b).PosSemidef) ∧ ∑ b, M b * A b = Y := by
  classical
  have hd := (hA false).isHermitian.sub (hA true).isHermitian
  let U := hd.eigenvectorUnitary
  let Φ : (I → ℂ) →+* Matrix I I ℂ :=
    (Unitary.conjStarAlgAut ℂ _ U).toAlgEquiv.toRingEquiv.toRingHom.comp (diagonalRingHom I ℂ)
  have hp (f : I → ℂ) (hf : ∀ i, 0 ≤ f i) : (Φ f).PosSemidef := by
    change (Unitary.conjStarAlgAut ℂ _ U (diagonal f)).PosSemidef
    rw [Unitary.conjStarAlgAut_apply]
    exact (PosSemidef.diagonal hf).mul_mul_conjTranspose_same _
  let l := hd.eigenvalues
  let p : I → ℂ := fun i => if 0 ≤ l i then 1 else 0
  let q : I → ℂ := fun i => if 0 ≤ l i then 0 else 1
  let s : I → ℂ := fun i => if 0 ≤ l i then (l i : ℂ) else 0
  let t : I → ℂ := fun i => if 0 ≤ l i then 0 else -(l i : ℂ)
  have hspec : A false - A true = Φ (s-t) := by
    convert hd.spectral_theorem using 1
    change Φ (s-t) = Φ (fun i => (l i : ℂ))
    congr 1
    funext i; simp only [Pi.sub_apply,s,t]; split_ifs <;> simp
  have hs : (Φ s).PosSemidef := hp _ fun i => by dsimp [s]; split_ifs <;> simp_all
  have ht : (Φ t).PosSemidef := hp _ fun i => by
    dsimp [t]
    split_ifs with h
    · exact le_rfl
    · exact neg_nonneg.mpr (RCLike.ofReal_nonpos.mpr (le_of_not_ge h))
  have hpq : Φ p + Φ q = 1 := by
    rw [← map_add,← Φ.map_one]
    congr 1
    funext i; simp only [Pi.add_apply,p,q]; split_ifs <;> simp
  have hpt : Φ p * Φ t = 0 := by
    rw [← map_mul,← Φ.map_zero]
    congr 1
    funext i; simp only [Pi.mul_apply,p,t]; split_ifs <;> simp
  have hqs : Φ q * Φ s = 0 := by
    rw [← map_mul,← Φ.map_zero]
    congr 1
    funext i; simp only [Pi.mul_apply,q,s]; split_ifs <;> simp
  let Y := A true + Φ s
  have h0 : Y - A false = Φ t := by
    rw [map_sub] at hspec
    dsimp [Y]
    linear_combination (norm := abel) -hspec
  have h1 : Y - A true = Φ s := by dsimp [Y]; abel
  let M : Bool → Matrix I I ℂ := fun b => if b then Φ q else Φ p
  have hm : IsPOVM M := by
    constructor
    · intro b; cases b
      · exact hp p fun i => by dsimp [p]; split_ifs <;> simp
      · exact hp q fun i => by dsimp [q]; split_ifs <;> simp
    · simpa [M,Fintype.sum_bool,add_comm] using hpq
  refine ⟨M,Y,hm,?_,?_⟩
  · intro b; cases b
    · rwa [h0]
    · rwa [h1]
  · have eqn (b : Bool) : M b * (Y-A b) = 0 := by
      cases b
      · rw [h0]; exact hpt
      · rw [h1]; exact hqs
    have win (b : Bool) : M b * A b = M b * Y := by
      have h := eqn b; rw [Matrix.mul_sub,sub_eq_zero] at h; exact h.symm
    simp_rw [win]
    rw [← Finset.sum_mul,hm.2,one_mul]

section
variable {n : ℕ} {d : Fin n → ℕ}
private abbrev Local (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) ℂ

private theorem tensor_mul (A B : (i : Fin n) → Local (d := d) i) :
    piTensor A * piTensor B = piTensor fun i => A i * B i := by
  ext x y
  simp only [piTensor,of_apply,Matrix.mul_apply,← Finset.prod_mul_distrib]
  symm
  apply Fintype.prod_sum

private theorem tensor_pos (A : (i : Fin n) → Local (d := d) i) (h : ∀ i, (A i).PosSemidef) :
    (piTensor A).PosSemidef := by
  choose B hB using fun i => gram (h i)
  have adj : (piTensor B)ᴴ = piTensor fun i => (B i)ᴴ := by
    ext x y
    simp [piTensor,conjTranspose_apply]
  have he : (piTensor B)ᴴ * piTensor B = piTensor A := by rw [adj,tensor_mul]; simp_rw [hB]
  rw [← he]
  exact posSemidef_conjTranspose_mul_self _

private theorem tensor_sum (A : (i : Fin n) → Bool → Local (d := d) i) :
    (∑ b : Fin n → Bool, piTensor fun i => A i (b i)) = piTensor fun i => ∑ z, A i z := by
  ext x y
  simp only [Matrix.sum_apply,piTensor,of_apply]
  symm
  apply Fintype.prod_sum

private theorem tensor_trace (A : (i : Fin n) → Local (d := d) i) :
    (piTensor A).trace = ∏ i, (A i).trace := by
  change (∑ x : (i : Fin n) → Fin (d i), ∏ i, A i (x i) (x i)) = ∏ i, ∑ j, A i j j
  symm
  apply Fintype.prod_sum

-- Expand the tensor product of the upper bounds into positive terms. Removing
-- the term in which every factor is the original state leaves a positive sum.
private theorem tensor_gap (A Y : (i : Fin n) → Local (d := d) i)
    (hA : ∀ i, (A i).PosSemidef) (hY : ∀ i, (Y i - A i).PosSemidef) :
    (piTensor Y - piTensor A).PosSemidef := by
  classical
  let B (i : Fin n) (b : Bool) := if b then Y i - A i else A i
  let T (x : Fin n → Bool) := piTensor fun i => B i (x i)
  let z : Fin n → Bool := fun _ => false
  have allsum : ∑ x, T x = piTensor Y := by
    dsimp only [T]
    rw [tensor_sum]
    congr 1
    funext i
    simp [B]
  have oneTerm : T z = piTensor A := rfl
  have rest := Finset.sum_erase_add (s := Finset.univ) T (Finset.mem_univ z)
  rw [allsum,oneTerm] at rest
  rw [← eq_sub_of_add_eq rest]
  apply Matrix.nonneg_iff_posSemidef.mp
  apply Finset.sum_nonneg
  intro x _
  apply Matrix.PosSemidef.nonneg
  apply tensor_pos
  intro i
  dsimp only [B]
  split_ifs
  · exact hY i
  · exact hA i
end

private theorem encoded_density {d : ℕ} (S : WildeQIT.QChannel (Fin 2) (Fin d))
    (z : Bool) (b : Basis) : WildeQIT.IsDensityOperator (S.apply (bb84 z b)) := by
  have data : (bb84 z b)ᴴ = bb84 z b ∧ bb84 z b * bb84 z b = bb84 z b ∧ (bb84 z b).trace = 1 := by
    cases z <;> cases b <;> refine ⟨?_, ?_, ?_⟩
    all_goals first
      | (ext i j; fin_cases i <;> fin_cases j <;> norm_num [bb84,Matrix.mul_apply,Fin.sum_univ_two])
      | norm_num [bb84,Matrix.trace,Fin.sum_univ_two]
  have hp := posSemidef_conjTranspose_mul_self (bb84 z b)
  rw [data.1,data.2.1] at hp
  constructor
  · exact Matrix.nonneg_iff_posSemidef.mp
      (Finset.sum_nonneg fun i _ => (hp.mul_mul_conjTranspose_same (S.K i)).nonneg)
  · simp only [WildeQIT.QChannel.apply,trace_sum,trace_mul_cycle (S.K _) (bb84 z b)]
    rw [← trace_sum,← Finset.sum_mul,S.complete,one_mul,data.2.2]



set_option synthInstance.maxSize 4096
private abbrev Word (n : ℕ) := Fin n → Bool

-- Push the subnormalized hidden blocks onto the padded words and record their syndrome.
private def splitBlocks {a m k : ℕ} {E : Type} (pad : Word a → Word m)
    (syn : Word m → Word k) (A : Word a → Matrix E E ℂ) (u : Word m) (v : Word k) :=
  ∑ z, if pad z = u ∧ syn u = v then A z else 0

private theorem sumSplit {a m k : ℕ} {E : Type} (pad : Word a → Word m)
    (syn : Word m → Word k) (A : Word a → Matrix E E ℂ) (u : Word m) :
    ∑ v, splitBlocks pad syn A u v = ∑ z, if pad z = u then A z else 0 := by
  classical
  unfold splitBlocks
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : pad z = u <;> simp [h]

private theorem splitCQ {a m k : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (pad : Word a → Word m) (syn : Word m → Word k) (A : Word a → Matrix E E ℂ)
    (ha : IsCQState A) : IsCQState (fun t : Word m × Word k => splitBlocks pad syn A t.1 t.2) := by
  classical
  constructor
  · intro t
    apply Matrix.nonneg_iff_posSemidef.mp
    apply Finset.sum_nonneg
    intro z _
    split_ifs
    · exact (ha.1 z).nonneg
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    simp_rw [← trace_sum,sumSplit]
    rw [Finset.sum_comm]
    simpa [trace_sum] using ha.2

private def rawBlock {a : ℕ} {d : Fin a → ℕ} (ρ : (i : Fin a) → Bool → Local (d := d) i)
    (z : Word a) := ((2:ℂ)^a)⁻¹ • piTensor (fun i => ρ i (z i))

private theorem rawDensity {a : ℕ} {d : Fin a → ℕ} (ρ : (i : Fin a) → Bool → Local (d := d) i)
    (hd : ∀ i b, WildeQIT.IsDensityOperator (ρ i b)) (z : Word a) :
    WildeQIT.IsDensityOperator (piTensor fun i => ρ i (z i)) :=
  ⟨tensor_pos _ fun i => (hd i _).1, by rw [tensor_trace]; simp [fun i => (hd i (z i)).2]⟩

private theorem rawCQ {a : ℕ} {d : Fin a → ℕ} (ρ : (i : Fin a) → Bool → Local (d := d) i)
    (hd : ∀ i b, WildeQIT.IsDensityOperator (ρ i b)) : IsCQState (rawBlock ρ) := by
  constructor
  · intro z
    apply (rawDensity ρ hd z).1.smul
    simpa only [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_ofNat] using Complex.zero_le_real.mpr (show 0 ≤ ((2:ℝ)^a)⁻¹ by positivity)
  · simp [rawBlock,trace_smul,fun z => (rawDensity ρ hd z).2,Word]

private theorem hidden_bound {a m k ℓ : ℕ} {d : Fin a → ℕ} (F : Finset (Hash m ℓ))
    (hF : IsTwoUniversal F) (pad : Word a → Word m) (hinj : Function.Injective pad)
    (syn : Word m → Word k) (ρ : (i : Fin a) → Bool → Local (d := d) i)
    (hd : ∀ i b, WildeQIT.IsDensityOperator (ρ i b)) :
    nonUniformity (hashedStateSide F (splitBlocks pad syn (rawBlock ρ))) ≤
      (2:ℝ)^(((ℓ:ℝ)+k)/2-1) * Real.sqrt (∏ i, guessProb (fun b => (1/2:ℂ) • ρ i b)) := by
  classical
  have hash := (lemma_1 F hF).2 k _ (splitCQ pad syn _ (rawCQ ρ hd))
  apply hash.trans
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by positivity)
  simp_rw [sumSplit]
  let A (i : Fin a) (b : Bool) := (1/2:ℂ) • ρ i b
  have ha (i b) : (A i b).PosSemidef := (hd i b).1.smul (by simp : (0:ℂ) ≤ 1/2)
  choose M Y hm hy he using fun i => binary_pair (A i) (ha i)
  have yp i : (Y i).PosSemidef := by simpa using (hy i false).add (ha i false)
  have tr i : ((Y i).trace.re : ℂ) = (Y i).trace := by
    apply Complex.ext
    · simp
    · simpa using (RCLike.nonneg_iff.mp (yp i).trace_nonneg).2.symm
  have val : (piTensor Y).trace.re = ∏ i, guessProb (A i) := by
    rw [tensor_trace]
    simp_rw [fun i => optimal_guess (A i) (Y i) (hy i) (M i) (hm i) (he i)]
    have prodEq := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => tr i)
    rw [← prodEq,← Complex.ofReal_prod,Complex.ofReal_re]
  calc
    _ ≤ (piTensor Y).trace.re := by
      apply csSup_le
      · let P (u : Word m) : Matrix ((i : Fin a) → Fin (d i)) ((i : Fin a) → Fin (d i)) ℂ :=
          if u = (fun _ => false) then 1 else 0
        have hp : IsPOVM P := by
          constructor
          · intro u; dsimp [P]; split_ifs <;> simp [PosSemidef.one,PosSemidef.zero]
          · simp [P]
        exact ⟨_,P,hp,rfl⟩
      · rintro _ ⟨B,hB,rfl⟩
        apply dual_bound _ _ _ B hB
        intro u
        by_cases h : ∃ z, pad z = u
        · obtain ⟨z,rfl⟩ := h
          simp only [hinj.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]
          have sc : rawBlock ρ z = piTensor (fun i => A i (z i)) := by
            ext j k; simp [rawBlock,A,piTensor,Finset.prod_mul_distrib,one_div]
          rw [sc]
          exact tensor_gap _ _ (fun i => ha i _) (fun i => hy i _)
        · simp only [not_exists] at h
          simpa [h] using tensor_pos Y yp
    _ = _ := val

private def zeroPad {a m : ℕ} (z : Word a) : Word m := fun j =>
  if h : j.val < a then z ⟨j.val,h⟩ else false

private theorem inject_pad {a m : ℕ} (h : a ≤ m) : Function.Injective (zeroPad (a := a) (m := m)) := by
  intro u v he
  funext j
  have hj := congrFun he (j.castLE h)
  simpa [zeroPad] using hj

private abbrev loc {m : ℕ} (I : Finset (Fin m)) := I.orderEmbOfFin rfl

private theorem other_mem {m : ℕ} (θ : Fin m → Basis) (b : Basis) (i : Fin m) :
    i ∈ indexSet θ b.other ↔ i ∉ indexSet θ b := by
  simp only [indexSet,Finset.mem_filter,Finset.mem_univ,true_and]
  cases b <;> cases θ i <;> decide

private def splitPi {m : ℕ} (θ : Fin m → Basis) (b : Basis) (D : Fin m → Type) :
    ((i : Fin m) → D i) ≃
      ((j : Fin (indexSet θ b).card) → D (loc (indexSet θ b) j)) ×
      ((j : Fin (indexSet θ b.other).card) → D (loc (indexSet θ b.other) j)) := by
  let I := indexSet θ b
  let J := indexSet θ b.other
  let u : Fin I.card ≃ {i // i ∈ I} := (I.orderIsoOfFin rfl).toEquiv
  let v : Fin J.card ≃ {i // i ∉ I} :=
    (J.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight (other_mem θ b))
  exact (Equiv.piEquivPiSubtypeProd (· ∈ I) D).trans (Equiv.prodCongr
    (Equiv.piCongrLeft (fun i : {i // i ∈ I} => D i) u).symm
    (Equiv.piCongrLeft (fun i : {i // i ∉ I} => D i) v).symm)

private theorem split_prod {m : ℕ} (θ : Fin m → Basis) (b : Basis) (f : Fin m → ℂ) :
    ∏ i, f i = (∏ j, f (loc (indexSet θ b) j)) * ∏ j, f (loc (indexSet θ b.other) j) := by
  let I := indexSet θ b
  let J := indexSet θ b.other
  have piece (L : Finset (Fin m)) : ∏ j, f (loc L j) = ∏ i ∈ L, f i := by
    rw [Finset.prod_subtype L (fun _ => Iff.rfl)]
    exact (L.orderIsoOfFin rfl).toEquiv.prod_comp (fun j : L => f j)
  have cj : J = Iᶜ := by ext i; exact (other_mem θ b i).trans Finset.mem_compl.symm
  rw [piece,piece]
  change _ = (∏ i ∈ I, f i) * ∏ i ∈ J, f i
  rw [cj,Finset.prod_mul_prod_compl]

private theorem hidden_entry {a m k ℓ : ℕ} {E : Type} (F : Finset (Hash m ℓ))
    (pad : Word a → Word m) (syn : Word m → Word k) (A : Word a → Matrix E E ℂ)
    (x : Word ℓ) (f f' : ↥F) (v v' : Word k) (i j : E) :
    hashedStateSide F (splitBlocks pad syn A) x ((f,v),i) ((f',v'),j) =
    if f = f' ∧ v = v' then (F.card:ℂ)⁻¹ *
      ∑ z, if f.val (pad z) = x ∧ syn (pad z) = v then A z i j else 0 else 0 := by
  classical
  rw [hashedStateSide,ensemble_entry]
  simp only [Prod.mk.injEq]
  split_ifs with h
  · simp only [Fintype.sum_prod_type]
    simp_rw [show ∀ (g : ↥F) (u : Word m) (v₁ : Word k),
      (g.val u = x ∧ g = f ∧ v₁ = v) ↔ (g = f ∧ v₁ = v ∧ g.val u = x) by grind]
    simp only [ite_and,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    simp only [splitBlocks,Matrix.sum_apply,
      one_div,Finset.mul_sum,Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_eq_single (pad z)]
    · split_ifs <;> simp_all
    · intro u _ hu
      simp [Ne.symm hu]
    · simp
  · rfl

private abbrev PublicFlag {m ℓ : ℕ} (F : Finset (Hash m ℓ)) (k : ℕ) := Word ℓ × ↥F × Word k

private def publicState {a m k ℓ : ℕ} {E : Type} (F : Finset (Hash m ℓ))
    (pad : Word a → Word m) (syn : Word m → Word k) (A : Word a → Matrix E E ℂ) :
    Matrix (PublicFlag F k × E) (PublicFlag F k × E) ℂ :=
  ∑ g : ↥F, ∑ z, ((F.card : ℂ)⁻¹) • (cproj (g.val (pad z),g,syn (pad z)) ⊗ₖ A z)

private theorem public_entry {a m k ℓ : ℕ} {E : Type} (F : Finset (Hash m ℓ))
    (pad : Word a → Word m) (syn : Word m → Word k) (A : Word a → Matrix E E ℂ)
    (v v' : PublicFlag F k) (i j : E) :
    publicState F pad syn A (v,i) (v',j) = if v = v' then
    (F.card:ℂ)⁻¹ * ∑ z, if v.2.1.val (pad z) = v.1 ∧ syn (pad z) = v.2.2 then A z i j else 0
    else 0 := by
  classical
  simp only [publicState,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.kroneckerMap_apply,cproj,of_apply]
  by_cases h : v = v'
  · subst v'
    simp only [if_true,and_self,Finset.mul_sum]
    rw [Finset.sum_eq_single v.2.1]
    · apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp_all [Prod.ext_iff]
    · intro g _ hg
      apply Finset.sum_eq_zero
      intro z _
      have hn : v ≠ (g.val (pad z),g,syn (pad z)) := fun e => hg (congrArg (fun t : PublicFlag F k => t.2.1) e).symm
      simp [hn]
    · simp
  · simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro g _
    apply Finset.sum_eq_zero
    intro z _
    have hn : ¬ (v = (g.val (pad z),g,syn (pad z)) ∧ v' = (g.val (pad z),g,syn (pad z))) :=
      fun h₁ => h (h₁.1.trans h₁.2.symm)
    simp [hn]

private theorem public_density {a m k ℓ : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (F : Finset (Hash m ℓ)) (hF : F.Nonempty) (pad : Word a → Word m) (syn : Word m → Word k)
    (A : Word a → Matrix E E ℂ) (ha : IsCQState A) :
    WildeQIT.IsDensityOperator (publicState F pad syn A) := by
  classical
  have proj (v : PublicFlag F k) : cproj v = diagonal (fun j => if j = v then (1:ℂ) else 0) := by
    ext x y
    by_cases h : x=y <;> by_cases h₁ : x=v <;> by_cases h₂ : y=v <;>
      simp_all [cproj]
  have ps (v : PublicFlag F k) : (cproj v).PosSemidef := by
    rw [proj]
    exact PosSemidef.diagonal fun j => by dsimp; split_ifs <;> simp
  have tr (v : PublicFlag F k) : (cproj v).trace = 1 := by rw [proj]; simp [Matrix.trace]
  constructor
  · apply nonneg_iff_posSemidef.mp
    apply Finset.sum_nonneg
    intro g _
    apply Finset.sum_nonneg
    intro z _
    apply PosSemidef.nonneg
    apply ((ps _).kronecker (ha.1 z)).smul
    simpa only [Complex.ofReal_inv,Complex.ofReal_natCast] using
      Complex.zero_le_real.mpr (show 0 ≤ ((F.card:ℝ)⁻¹) by positivity)
  · have hn : (F.card:ℂ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
    simp only [publicState,trace_sum,trace_smul,trace_kronecker,tr,one_mul,smul_eq_mul,← Finset.mul_sum,ha.2,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_inv_cancel₀ hn]


private abbrev Side {m ℓ : ℕ} (F : Finset (Hash m ℓ)) (k k' : ℕ) :=
  Word ℓ × ↥F × ↥F × Word k × Word k'

private def fixedState {m ℓ k k' : ℕ} (F : Finset (Hash m ℓ)) {d : Fin m → ℕ}
    (S : (i : Fin m) → WildeQIT.QChannel (Fin 2) (Fin (d i))) (θ : Fin m → Basis) (b : Basis)
    (sb : Word m → Word k) (sc : Word m → Word k') (x : Word ℓ) :
    Matrix (Side F k k' × ((i : Fin m) → Fin (d i))) (Side F k k' × ((i : Fin m) → Fin (d i))) ℂ :=
  Matrix.of fun ⟨u,i⟩ ⟨v,j⟩ => if u = v then
    (1 / ((2:ℂ)^m * (F.card:ℂ)^2)) *
      ∑ z : Word m, if
        (hashFor u.2.1.val u.2.2.1.val b) (restrictPad z (indexSet θ b)) = x ∧
        (hashFor u.2.1.val u.2.2.1.val b.other) (restrictPad z (indexSet θ b.other)) = u.1 ∧
        sb (restrictPad z (indexSet θ b)) = u.2.2.2.1 ∧
        sc (restrictPad z (indexSet θ b.other)) = u.2.2.2.2 then bobState S z θ i j else 0
    else 0

private theorem flag_sum {T G : Type} [Fintype T] [Fintype G] [DecidableEq T] [DecidableEq G]
    (t : T) (f g : G) (p : T → G → G → Prop) 
    [∀ a b c, Decidable (p a b c)] (v : T → ℂ) :
    (∑ a, ∑ i, ∑ j, if a=t ∧ i=f ∧ j=g ∧ p a i j then v a else 0) =
      if p t f g then v t else 0 := by
  classical
  simp only [ite_and,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_ite_irrel,Finset.sum_const_zero]

private theorem full_average {m ℓ k k' : ℕ} (F : Finset (Hash m ℓ)) {d : Fin m → ℕ}
    (S : (i : Fin m) → WildeQIT.QChannel (Fin 2) (Fin (d i)))
    (sb : (Fin m → Basis) → Word m → Word k) (sc : (Fin m → Basis) → Word m → Word k') :
    deltaSecSyn F S sb sc = (1/2^m : ℝ) * ∑ θ,
      nonUniformity (fixedState F S θ (choiceC' S).other (sb θ) (sc θ)) := by
  classical
  let e : (((Word ℓ) × (Fin m → Basis) × ↥F × ↥F × Word k × Word k') × ((i : Fin m) → Fin (d i))) ≃
      ((Side F k k' × ((i : Fin m) → Fin (d i))) × (Fin m → Basis)) :=
    { toFun := fun ⟨⟨a,t,r⟩,i⟩ => (((a,r),i),t)
      invFun := fun ⟨⟨⟨a,r⟩,i⟩,t⟩ => ((a,t,r),i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply dist_blocks e _ (by positivity) (secStateSyn F S sb sc)
    (fun θ => fixedState F S θ (choiceC' S).other (sb θ) (sc θ))
  rintro x ⟨⟨a,t,f,g,v,s⟩,i⟩ ⟨⟨a',t',f',g',v',s'⟩,j⟩
  dsimp only [e,Equiv.coe_fn_mk]
  rw [secStateSyn,ensemble_entry]
  dsimp only [fixedState,of_apply]
  have hh : (choiceC' S).other.other = choiceC' S := by cases choiceC' S <;> rfl
  simp only [Prod.mk.injEq,hh]
  split_ifs <;> try grind
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  convert flag_sum t f g (fun θ h l =>
      (hashFor h.val l.val (choiceC' S).other) (restrictPad z (indexSet θ (choiceC' S).other)) = x ∧
      (hashFor h.val l.val (choiceC' S)) (restrictPad z (indexSet θ (choiceC' S))) = a ∧
      sb θ (restrictPad z (indexSet θ (choiceC' S).other)) = v ∧
      sc θ (restrictPad z (indexSet θ (choiceC' S))) = s)
    (fun θ => (1 / ((2:ℂ)^m * (2:ℂ)^m * (F.card:ℂ)^2)) * bobState S z θ i j) using 1
  · push_cast
    congr 1
    funext θ
    congr 1
    funext h
    congr 1
    funext l
    split_ifs <;> grind
  · push_cast
    split_ifs <;> ring

private theorem separate_sum {Z H C : Type} [Fintype Z] [Fintype H] [Fintype C]
    (e : Z ≃ H × C) (c h k : ℂ) (L : Z → ℂ) (U : H → ℂ) (V : C → ℂ)
    (step : ∀ z, c * L z = (h * U (e z).1) * (k * V (e z).2)) :
    c * ∑ z, L z = (h * ∑ u, U u) * (k * ∑ v, V v) := by
  rw [Finset.mul_sum]
  simp_rw [step]
  rw [e.sum_comp (fun p => (h*U p.1)*(k*V p.2))]
  simp only [Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

private def seed {G : Type} (b : Basis) (f g : G) : G := hashFor f g b

private def tags {m ℓ k k' : ℕ} {F : Finset (Hash m ℓ)} (b : Basis) :
    Side F k k' ≃ ((↥F × Word k) × PublicFlag F k') where
  toFun := fun ⟨a,f,g,v,s⟩ => ((seed b f g,v),(a,seed b.other f g,s))
  invFun := fun ⟨⟨h,v⟩,a,c,s⟩ => (a,seed b h c,seed b.other h c,v,s)
  left_inv := fun ⟨_,_,_,_,_⟩ => by cases b <;> rfl
  right_inv := fun ⟨⟨_,_⟩,_,_,_⟩ => by cases b <;> rfl

private def interleave {A B C D : Type} : (A × B) × (C × D) ≃ (A × C) × (B × D) where
  toFun := fun ⟨⟨a,b⟩,c,d⟩ => ((a,c),(b,d))
  invFun := fun ⟨⟨a,c⟩,b,d⟩ => ((a,b),(c,d))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem fixed_distance {m ℓ k k' : ℕ} (F : Finset (Hash m ℓ)) (hF : IsTwoUniversal F)
    {d : Fin m → ℕ} (S : (i : Fin m) → WildeQIT.QChannel (Fin 2) (Fin (d i)))
    (θ : Fin m → Basis) (b : Basis) (sb : Word m → Word k) (sc : Word m → Word k') :
    let I := indexSet θ b
    let states := fun (t : Fin I.card) (z : Bool) => (S (loc I t)).apply (bb84 z (θ (loc I t)))
    nonUniformity (fixedState F S θ b sb sc) =
      nonUniformity (hashedStateSide F (splitBlocks (zeroPad (m := m)) sb (rawBlock states))) := by
  classical
  let I := indexSet θ b
  let J := indexSet θ b.other
  let ρ (L : Finset (Fin m)) (i : Fin L.card) (z : Bool) :=
    (S (loc L i)).apply (bb84 z (θ (loc L i)))
  have density L i z : WildeQIT.IsDensityOperator (ρ L i z) := encoded_density _ _ _
  let H := hashedStateSide F (splitBlocks (zeroPad (m := m)) sb (rawBlock (ρ I)))
  let C := publicState F (zeroPad (m := m)) sc (rawBlock (ρ J))
  let qb := splitPi θ b (fun i => Fin (d i))
  let words := splitPi θ b (fun _ => Bool)
  let e := ((tags (F := F) (k := k) (k' := k') b).prodCongr qb).trans interleave
  have mass : (2:ℂ)^m = (2:ℂ)^I.card * (2:ℂ)^J.card := by
    have := Fintype.card_congr words
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod] at this
    exact_mod_cast this
  have fact (x : Word ℓ) (u v : Side F k k') (i j : (t : Fin m) → Fin (d t)) :
      fixedState F S θ b sb sc x (u,i) (v,j) = ((H x) ⊗ₖ C) (e (u,i)) (e (v,j)) := by
    let h (w : Side F k k') := (tags b w).1
    let g (w : Side F k k') := (tags b w).2
    change (if u = v then _ else 0) =
      H x (h u,(qb i).1) (h v,(qb j).1) * C (g u,(qb i).2) (g v,(qb j).2)
    dsimp only [H,C]
    rw [show h u = ((h u).1,(h u).2) from rfl,show h v = ((h v).1,(h v).2) from rfl,
      hidden_entry,public_entry]
    by_cases eq : u = v
    · subst v
      simp only [if_true,and_self]
      apply separate_sum words
      intro z
      have padH : restrictPad z I = zeroPad (m := m) (words z).1 := rfl
      have padC : restrictPad z J = zeroPad (m := m) (words z).2 := rfl
      have state : bobState S z θ i j =
          piTensor (fun t => ρ I t ((words z).1 t)) (qb i).1 (qb j).1 *
          piTensor (fun t => ρ J t ((words z).2 t)) (qb i).2 (qb j).2 := by
        apply split_prod θ b (fun t => (S t).apply (bb84 (z t) (θ t)) (i t) (j t))
      have hashH : hashFor u.2.1.val u.2.2.1.val b = (h u).1.val := by cases b <;> rfl
      have hashC : hashFor u.2.1.val u.2.2.1.val b.other = (g u).2.1.val := by cases b <;> rfl
      change (1 / ((2:ℂ)^m * (F.card:ℂ)^2)) *
          (if hashFor u.2.1.val u.2.2.1.val b (restrictPad z I) = x ∧ hashFor u.2.1.val u.2.2.1.val b.other (restrictPad z J) = u.1 ∧
              sb (restrictPad z I) = u.2.2.2.1 ∧ sc (restrictPad z J) = u.2.2.2.2
            then bobState S z θ i j else 0) = _
      rw [padH,padC,hashH,hashC,state,mass]
      dsimp only [rawBlock, Matrix.smul_apply,smul_eq_mul]
      change _ = ((F.card:ℂ)⁻¹ *
          (if (h u).1.val (zeroPad (words z).1) = x ∧ sb (zeroPad (words z).1) = u.2.2.2.1
          then _ else 0)) * ((F.card:ℂ)⁻¹ *
          (if (g u).2.1.val (zeroPad (words z).2) = u.1 ∧ sc (zeroPad (words z).2) = u.2.2.2.2
          then _ else 0))
      split_ifs <;> simp_all only [not_and,mul_zero,zero_mul] <;> try contradiction
      all_goals grind
    · rw [if_neg eq]
      by_cases h₁ : (h u).1 = (h v).1 ∧ (h u).2 = (h v).2
      · have h₂ : g u ≠ g v := fun eg => eq ((tags b).injective (Prod.ext (Prod.ext h₁.1 h₁.2) eg))
        rw [if_neg h₂,mul_zero]
      · rw [if_neg h₁,zero_mul]
  have rel := dist_relabel e (fixedState F S θ b sb sc) (fun x => (H x) ⊗ₖ C)
    (fun x u v => fact x u.1 v.1 u.2 v.2)
  rw [rel,drop_ancilla _ _ (public_density F hF.1 _ _ _ (rawCQ _ (density J)))]

private theorem fixed_bound {m ℓ k k' : ℕ} (F : Finset (Hash m ℓ)) (hF : IsTwoUniversal F)
    {d : Fin m → ℕ} (S : (i : Fin m) → WildeQIT.QChannel (Fin 2) (Fin (d i)))
    (θ : Fin m → Basis) (b : Basis) (sb : Word m → Word k) (sc : Word m → Word k') :
    nonUniformity (fixedState F S θ b sb sc) ≤ (2:ℝ)^(((ℓ:ℝ)+k)/2-1) *
      Real.sqrt (∏ i ∈ indexSet θ b, PgBasis (S i).apply b) := by
  classical
  let I := indexSet θ b
  let ρ (L : Finset (Fin m)) (i : Fin L.card) (z : Bool) :=
    (S (loc L i)).apply (bb84 z (θ (loc L i)))
  have density L i z : WildeQIT.IsDensityOperator (ρ L i z) := encoded_density _ _ _
  rw [fixed_distance F hF S θ b sb sc]
  have hh := hidden_bound F hF (zeroPad (a := I.card) (m := m))
    (inject_pad (by simpa using I.card_le_univ)) sb (ρ I) (density I)
  apply hh.trans_eq
  congr 2
  have matchBasis (t : Fin I.card) : θ (loc I t) = b :=
    (Finset.mem_filter.mp ((I.orderIsoOfFin rfl t).property)).2
  change (∏ t, guessProb (fun z => (1/2:ℂ) • (S (loc I t)).apply (bb84 z (θ (loc I t))))) = _
  simp_rw [matchBasis]
  rw [Finset.prod_subtype I (fun _ => Iff.rfl)]
  exact (I.orderIsoOfFin rfl).toEquiv.prod_comp (fun i : I => PgBasis (S i).apply b)

theorem solution {m ℓ k k' : ℕ} (𝓕 : Finset (Hash m ℓ)) (h𝓕 : IsTwoUniversal 𝓕)
    {d : Fin m → ℕ} (S : (i : Fin m) → WildeQIT.QChannel (Fin 2) (Fin (d i)))
    (synBar : (Fin m → Basis) → (Fin m → Bool) → (Fin k → Bool))
    (synC : (Fin m → Basis) → (Fin m → Bool) → (Fin k' → Bool)) :
    deltaSecSyn 𝓕 S synBar synC ≤ (2 : ℝ)^(((ℓ:ℝ)+k)/2-1) *
      ((1/2^m : ℝ) * ∑ θ : Fin m → Basis, Real.sqrt
        (∏ i ∈ indexSet θ (choiceC' S).other, PgBasis (S i).apply (choiceC' S).other)) := by
  rw [full_average]
  calc
    _ ≤ (1/2^m : ℝ) * ∑ θ, (2:ℝ)^(((ℓ:ℝ)+k)/2-1) *
          Real.sqrt (∏ i ∈ indexSet θ (choiceC' S).other, PgBasis (S i).apply (choiceC' S).other) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ =>
        fixed_bound 𝓕 h𝓕 S θ (choiceC' S).other (synBar θ) (synC θ)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring
