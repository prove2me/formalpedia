-- Prove2me | solution 2 for MFInterchange.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:18:39.944483+00:00
-- url     : https://prove2.me/submissions/c8746de5-35f4-449e-b867-e5654cd11d37

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_65.hex_75.Thm_KWSpectrum_Estimator_eq_17
import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20

open MFInterchange Finset Matrix
namespace InterchangePort

theorem word_perm_iff {n d : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n → Fin d) :
    x = y ∘ σ.symm ↔ ∀ j, x (σ j) = y j := by
  constructor
  · rintro rfl j; simp
  · intro h; funext j; simpa using h (σ.symm j)

theorem delete_zero_entry {d m : ℕ} (p : Fin (m+1)) (τ : Equiv.Perm (Fin m))
    (x y : Fin m → Fin d) (a : Fin d) :
    P d (Equiv.Perm.decomposeFin.symm (p,τ)) (Fin.cons (α := fun _ => Fin d) a x) (Fin.cons (α := fun _ => Fin d) a y) =
      if Fin.cons (α := fun _ => Fin d) a x p = a then P d τ x y else 0 := by
  classical
  simp only [P,QAlgorithms.Schur.tensorPermutation,Matrix.of_apply,word_perm_iff]
  by_cases h : Fin.cons (α := fun _ => Fin d) a x p = a
  · rw [if_pos h]
    have hs (j : Fin (m+1)) : Fin.cons (α := fun _ => Fin d) a x (Equiv.swap 0 p j) = Fin.cons (α := fun _ => Fin d) a x j := by
      by_cases e : j = 0
      · simpa [e] using h
      by_cases e' : j = p
      · simpa [e'] using h.symm
      rw [Equiv.swap_apply_of_ne_of_ne e e']
    congr 1
    apply propext
    constructor
    · intro he j
      simpa [hs] using he j.succ
    · intro he j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using h
      · simpa [hs] using he k
  · rw [if_neg h,if_neg]
    exact fun he => h (by simpa using he 0)

/-- Deleting the first site from a permutation multiplies the smaller
permutation operator by d exactly when that site was fixed. -/
theorem partial_trace_permutation {d m : ℕ} (p : Fin (m+1)) (τ : Equiv.Perm (Fin m)) :
    ptrace 0 (P d (Equiv.Perm.decomposeFin.symm (p,τ))) =
      (if p=0 then (d : ℂ) else 1) • P d τ := by
  classical
  ext x y
  change (∑ a : Fin d, P d _ (Fin.insertNth 0 a x) (Fin.insertNth 0 a y)) = _
  simp only [Fin.insertNth_zero',delete_zero_entry,Matrix.smul_apply,smul_eq_mul]
  induction p using Fin.cases with
  | zero => simp
  | succ k => simp

theorem embed_perm_zero {d m : ℕ} (τ : Equiv.Perm (Fin m)) :
    embed 0 (P d τ) = P d (Equiv.Perm.decomposeFin.symm (0,τ)) := by
  classical
  ext u v
  simp only [embed, P,QAlgorithms.Schur.tensorPermutation, Matrix.of_apply,word_perm_iff]
  by_cases h : u 0 = v 0
  · rw [if_pos h]
    congr 1
    apply propext
    constructor
    · intro he j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using h
      · simpa [Fin.removeNth] using he k
    · intro he k
      simpa [Fin.removeNth] using he k.succ
  · rw [if_neg h,if_neg]
    exact fun he => h (by simpa using he 0)

end InterchangePort


open MFInterchange Matrix Finset
open QAlgorithms QAlgorithms.Schur
namespace InterchangePort

/-- Trace of a physical isotypic projector in terms of both Schur–Weyl factors. -/
theorem isotypic_dimension {d n : ℕ} (lam : Omega d n) :
    (Pi lam).trace = (dimV lam : ℂ) * (dimW lam : ℂ) := by
  classical
  have hl : leftRegular (1 : Equiv.Perm (Fin n)) = 1 := by
    ext x y
    simp [leftRegular, Matrix.one_apply]
  have char : spechtCharacter lam 1 = (dimW lam : ℂ) := by
    rw [spechtCharacter, hl, Matrix.one_mul]
    let W := spechtSpace lam
    let B := EuclideanSpace.basisFun (Equiv.Perm (Fin n)) ℂ
    have proj : LinearMap.IsProj W W.starProjection.toLinearMap :=
      ⟨W.starProjection_apply_mem, fun x hx => W.starProjection_eq_self_iff.mpr hx⟩
    have ht := proj.trace
    rw [LinearMap.trace_eq_matrix_trace ℂ B.toBasis] at ht
    change (spechtProjection lam).trace = (Module.finrank ℂ W : ℂ)
    rw [← ht]
    apply congrArg Matrix.trace
    ext x y
    simp [spechtProjection, LinearMap.toMatrix_apply, B, W, QAlgorithms.ket,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_repr]
  have h := (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.2.2.2.2.2 (1 : Equiv.Perm (Fin n))
  have h1 : tensorPermutation d n 1 = 1 := by ext x y; rfl
  simpa only [h1, Matrix.one_mul, char,Pi,dimV] using h

/-- Trace duality between inserting an identity qudit and tracing out that qudit. -/
theorem trace_embed_mul {d m : ℕ} (i : Fin (m+1)) (A : Op d m) (X : Op d (m+1)) :
    (embed i A * X).trace = (A * ptrace i X).trace := by
  classical
  change (∑ u, ∑ v, embed i A u v * X v u) = ∑ x, ∑ y, A x y * (∑ a, X (i.insertNth a y) (i.insertNth a x))
  let E := i.insertNthEquiv (fun _ => Fin d)
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp E (fun v => embed i A _ v * X v _), Fintype.sum_prod_type]
  simp only [E, Fin.insertNthEquiv, Equiv.coe_fn_mk, embed, Matrix.of_apply,
    Fin.insertNth_apply_same, Fin.removeNth_insertNth, ite_mul, zero_mul, ← Finset.ite_sum_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

end InterchangePort


open MFInterchange QAlgorithms.Schur Finset Matrix
open scoped ComplexOrder
namespace InterchangePort

private noncomputable def permutationSpan (d n : ℕ) := Submodule.span ℂ (Set.range (P d (n := n)))

private theorem pi_mem_permutationSpan {d n : ℕ} (lam : Omega d n) : Pi lam ∈ permutationSpan d n := by
  classical
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro g _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,rfl⟩)

private noncomputable def traceOut {d m : ℕ} (i : Fin (m+1)) : Op d (m+1) →ₗ[ℂ] Op d m where
  toFun := ptrace i
  map_add' A B := by ext x y; simp [ptrace,Finset.sum_add_distrib]
  map_smul' z A := by ext x y; simp [ptrace,Finset.mul_sum]

private theorem ptrace_zero_mem {d m : ℕ} (lam : Omega d (m+1)) :
    ptrace 0 (Pi lam) ∈ permutationSpan d m := by
  classical
  change traceOut 0 (_ • ∑ g, _ • tensorPermutation d (m+1) g) ∈ _
  rw [map_smul,map_sum]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro g _
  rw [map_smul]
  apply Submodule.smul_mem
  obtain ⟨⟨p,τ⟩,rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective g
  change ptrace 0 (P d _) ∈ _
  rw [partial_trace_permutation]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ,rfl⟩)

private theorem perm_adjoint {d m : ℕ} (g : Equiv.Perm (Fin m)) : (P d g)ᴴ = P d g⁻¹ := by
  ext x y
  simp only [P,tensorPermutation,Matrix.conjTranspose_apply, Matrix.of_apply,apply_ite star,star_one,star_zero]
  congr 1
  apply propext
  rw [word_perm_iff,word_perm_iff]
  constructor
  · intro h i; simpa using (h (g.symm i)).symm
  · intro h i; simpa using (h (g i)).symm

private theorem perm_trace_ext {d m : ℕ} {A B : Op d m}
    (ha : A ∈ permutationSpan d m) (hb : B ∈ permutationSpan d m)
    (he : ∀ g, (P d g * A).trace = (P d g * B).trace) : A = B := by
  let X := A-B
  have hX : X ∈ permutationSpan d m := Submodule.sub_mem _ ha hb
  have zeroTest (g : Equiv.Perm (Fin m)) : (P d g * X).trace = 0 := by
    rw [show X = A-B from rfl, Matrix.mul_sub,Matrix.trace_sub,he,sub_self]
  have orth (Y : Op d m) (hY : Y ∈ permutationSpan d m) : (Yᴴ * X).trace = 0 := by
    induction hY using Submodule.span_induction with
    | mem y hy => obtain ⟨g,rfl⟩ := hy; rw [perm_adjoint,zeroTest]
    | zero => simp
    | add y z _ _ hy hz => simp [Matrix.add_mul,hy,hz]
    | smul k y _ hy => simp [hy]
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (orth X hX))

private theorem dimV_ne {d m : ℕ} (nu : Omega d m) : (dimV nu : ℂ) ≠ 0 := by
  have hp := KWSpectrum.Estimator.eq_2_4_projections nu
  intro h
  apply hp.1
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  change ((Pi nu)ᴴ * Pi nu).trace = 0
  rw [show (Pi nu)ᴴ = Pi nu from hp.2.1,show Pi nu * Pi nu = Pi nu from hp.2.2.1,
    isotypic_dimension,h,zero_mul]

/-- The one-box restriction character identity implies the physical partial
trace formula directly in the permutation algebra, including one remaining site. -/
theorem one_site_branch_trace {d m : ℕ} (lam : Omega d (m+1))
    (hbranch : ∀ g : Equiv.Perm (Fin m), spechtCharacter lam (Equiv.Perm.decomposeFin.symm (0,g)) =
      ∑ nu ∈ minusSet lam, spechtCharacter nu g) :
    ptrace 0 (Pi lam) = ∑ nu ∈ minusSet lam, ((dimV lam : ℂ) / (dimV nu : ℂ)) • Pi nu := by
  classical
  apply perm_trace_ext (ptrace_zero_mem lam)
  · exact Submodule.sum_mem _ fun nu _ => Submodule.smul_mem _ _ (pi_mem_permutationSpan nu)
  · intro g
    rw [← trace_embed_mul,embed_perm_zero,Finset.mul_sum,Matrix.trace_sum]
    have ht {k : ℕ} (nu : Omega d k) (σ : Equiv.Perm (Fin k)) :
        (P d σ * Pi nu).trace = (dimV nu : ℂ) * spechtCharacter nu σ :=
      (KWSpectrum.Estimator.eq_2_4_projections nu).2.2.2.2.2.2.2 σ
    rw [ht,hbranch,Finset.mul_sum]
    refine Finset.sum_congr rfl fun nu _ => ?_
    rw [Matrix.mul_smul,Matrix.trace_smul,ht,smul_eq_mul]
    field_simp [dimV_ne nu]

theorem perm_entries {d m : ℕ} (b : Omega d m) (σ : Equiv.Perm (Fin m))
    (x y : Fin m → Fin d) : Pi b (x ∘ σ) (y ∘ σ) = Pi b x y := by
  classical
  have h := (KWSpectrum.Estimator.eq_2_4_projections b).2.2.2.2.2.2.1 σ
  have e := congrArg (fun X : Op d m => X x (y ∘ σ)) h.eq
  change (Pi b * P d σ) x (y ∘ σ) = (P d σ * Pi b) x (y ∘ σ) at e
  have key (z : Fin m → Fin d) : x = z ∘ σ.symm ↔ z = x ∘ σ := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  have ey : (y ∘ σ) ∘ σ.symm = y := by ext; simp
  simpa only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, ey, key,
    mul_ite, ite_mul, mul_one, one_mul, zero_mul, mul_zero, sum_ite_eq',
    Finset.mem_univ, if_true] using e.symm

theorem inserted_zero {d m : ℕ} (i : Fin (m+1)) (a : Fin d) (x : Fin m → Fin d) :
    Fin.insertNth i a x = Fin.insertNth 0 a x ∘ ((finSuccEquiv' i).trans (finSuccEquiv' 0).symm) := by
  funext j
  induction j using Fin.succAboveCases i with
  | x => simp
  | p j => simp

theorem branch_trace {d m : ℕ} (i : Fin (m+1)) (lam : Omega d (m+1))
    (hbranch : ∀ g : Equiv.Perm (Fin m), spechtCharacter lam (Equiv.Perm.decomposeFin.symm (0,g)) =
      ∑ nu ∈ minusSet lam, spechtCharacter nu g) :
    ptrace i (Pi lam) = ∑ nu ∈ minusSet lam, ((dimV lam : ℂ) / (dimV nu : ℂ)) • Pi nu := by
  rw [← one_site_branch_trace lam hbranch]
  ext x y
  change (∑ a, Pi lam (Fin.insertNth i a x) (Fin.insertNth i a y)) = ∑ a : Fin d, Pi lam (Fin.insertNth 0 a x) (Fin.insertNth 0 a y)
  apply Finset.sum_congr rfl
  intro a _
  rw [inserted_zero i a x,inserted_zero i a y,perm_entries]

end InterchangePort


open MFInterchange QAlgorithms.Schur Finset
namespace InterchangePort

abbrev enlargeAlphabet {d n : ℕ} (lam : Omega d n) : Omega (d+1) n :=
  ⟨lam.val,lam.property.1,lam.property.2.trans (Nat.le_succ _)⟩

/-- The formal filling convention implies weak monotonicity in the diagram's product order. -/
private theorem filling_mono {d n : ℕ} {lam : Omega d n} {T : lam.val.cells → Fin d}
    (hT : IsSemistandardFilling lam T) {x y : lam.val.cells} (h : x.val ≤ y.val) : T x ≤ T y := by
  let c : lam.val.cells := ⟨(x.val.1,y.val.2),lam.val.isLowerSet
    (show (x.val.1,y.val.2) ≤ y.val from ⟨h.1,le_rfl⟩) y.property⟩
  have h1 : T x ≤ T c := by
    rcases h.2.eq_or_lt with he|hl
    · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext rfl he)))
    · exact (hT x c).1 rfl hl
  apply h1.trans
  rcases h.1.eq_or_lt with he|hl
  · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext he rfl)))
  · exact ((hT c y).2 rfl hl).le

abbrev Marked {d m : ℕ} (lam : Omega d (m+1)) :=
  {T : lam.val.cells → Fin (d+1) // IsSemistandardFilling (enlargeAlphabet lam) T ∧
    ∃! c, T c = Fin.last d}

abbrev Smaller {d m : ℕ} (lam : Omega d (m+1)) :=
  Σ nu : {nu : Omega d m // nu.val ≤ lam.val},
    {T : nu.val.val.cells → Fin d // IsSemistandardFilling nu.val T}

private noncomputable def markedCell {d m : ℕ} {lam : Omega d (m+1)} (T : Marked lam) :=
  T.property.2.choose

private theorem marked_cell_iff {d m : ℕ} {lam : Omega d (m+1)} (T : Marked lam)
    (a : lam.val.cells) : T.val a = Fin.last d ↔ a = markedCell T :=
  ⟨fun h => T.property.2.choose_spec.2 a h,fun e => e ▸ T.property.2.choose_spec.1⟩

private noncomputable def removeMarked {d m : ℕ} {lam : Omega d (m+1)} (T : Marked lam) :
    {nu : Omega d m // nu.val ≤ lam.val} := by
  classical
  let x := markedCell T
  let D : YoungDiagram :=
    { cells := lam.val.cells.erase x.val
      isLowerSet := by
        intro b a hab hb
        obtain ⟨hbne,hbmem⟩ := mem_erase.mp hb
        have ha := lam.val.isLowerSet hab hbmem
        refine mem_erase.mpr ⟨?_,ha⟩
        intro eax
        have ha' : (⟨a,ha⟩ : lam.val.cells) = x := Subtype.ext eax
        have he : T.val x ≤ T.val ⟨b,hbmem⟩ := ha' ▸ filling_mono T.property.1 hab
        rw [(marked_cell_iff T x).mpr rfl] at he
        have heb := (marked_cell_iff T ⟨b,hbmem⟩).mp (le_antisymm (Fin.le_last _) he)
        exact hbne (congrArg Subtype.val heb) }
  have hle : D ≤ lam.val := fun _ h => (mem_erase.mp h).2
  have hcard : D.card = m := by
    change (lam.val.cells.erase x.val).card = m
    rw [card_erase_of_mem x.property, ← YoungDiagram.card,lam.property.1,Nat.add_sub_cancel]
  have hrows : D.colLen 0 ≤ lam.val.colLen 0 := by
    by_contra! he
    have h := hle (YoungDiagram.mem_iff_lt_colLen.mpr he : (lam.val.colLen 0,0) ∈ D)
    exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp h)
  exact ⟨⟨D,hcard,hrows.trans lam.property.2⟩,hle⟩

private theorem mem_removeMarked {d m : ℕ} {lam : Omega d (m+1)} (T : Marked lam)
    (a : ℕ × ℕ) : a ∈ (removeMarked T).val.val.cells ↔ a ≠ (markedCell T).val ∧ a ∈ lam.val.cells :=
  Finset.mem_erase

private theorem missing_singleton {d m : ℕ} {lam : Omega d (m+1)}
    (nu : {nu : Omega d m // nu.val ≤ lam.val}) :
    ∃ a, lam.val.cells \ nu.val.val.cells = {a} := by
  apply Finset.card_eq_one.mp
  rw [card_sdiff_of_subset nu.property]
  change lam.val.card - nu.val.val.card = 1
  rw [lam.property.1,nu.val.property.1,Nat.add_sub_cancel_left]

private noncomputable def forgetMarked {d m : ℕ} {lam : Omega d (m+1)} (T : Marked lam) : Smaller lam := by
  classical
  let nu := removeMarked T
  let emb (a : nu.val.val.cells) : lam.val.cells := ⟨a.val,nu.property a.property⟩
  have hlt (a : nu.val.val.cells) : (T.val (emb a)).val < d := by
    have hn : T.val (emb a) ≠ Fin.last d := fun h =>
      ((mem_removeMarked T _).mp a.property).1 (congrArg Subtype.val ((marked_cell_iff T _).mp h))
    exact Fin.val_lt_last hn
  let f (a : nu.val.val.cells) : Fin d := ⟨_,hlt a⟩
  exact ⟨nu,f,fun a b => ⟨fun h hl => (T.property.1 (emb a) (emb b)).1 h hl,
    fun h hl => (T.property.1 (emb a) (emb b)).2 h hl⟩⟩

private noncomputable def restoreMarked {d m : ℕ} {lam : Omega d (m+1)} (p : Smaller lam) : Marked lam := by
  classical
  let nu := p.1
  let f (a : lam.val.cells) : Fin (d+1) :=
    if h : a.val ∈ nu.val.val.cells then (p.2.val ⟨a.val,h⟩).castSucc else Fin.last d
  have fin (a : lam.val.cells) (h : a.val ∈ nu.val.val.cells) : f a = (p.2.val ⟨a.val,h⟩).castSucc := dif_pos h
  have fout (a : lam.val.cells) (h : a.val ∉ nu.val.val.cells) : f a = Fin.last d := dif_neg h
  let c := (missing_singleton nu).choose
  have hc : lam.val.cells \ nu.val.val.cells = {c} := (missing_singleton nu).choose_spec
  have hout (a : lam.val.cells) : a.val ∉ nu.val.val.cells ↔ a.val = c := by
    have hi : a.val ∈ lam.val.cells \ nu.val.val.cells ↔ a.val = c := by rw [hc,mem_singleton]
    simpa [a.property] using hi
  refine ⟨f,?_,?_⟩
  · intro a b
    constructor
    · intro hr hlt
      by_cases hb : b.val ∈ nu.val.val.cells
      · have ha := nu.val.val.isLowerSet (show a.val ≤ b.val from ⟨hr.le,hlt.le⟩) hb
        rw [fin a ha,fin b hb]
        exact (p.2.property ⟨a.val,ha⟩ ⟨b.val,hb⟩).1 hr hlt
      · rw [fout b hb]; exact Fin.le_last _
    · intro hcol hlt
      by_cases hb : b.val ∈ nu.val.val.cells
      · have ha := nu.val.val.isLowerSet (show a.val ≤ b.val from ⟨hlt.le,hcol.le⟩) hb
        rw [fin a ha,fin b hb]
        exact (p.2.property ⟨a.val,ha⟩ ⟨b.val,hb⟩).2 hcol hlt
      · have ha : a.val ∈ nu.val.val.cells := by
          by_contra hn
          exact hlt.ne (congrArg Prod.fst (((hout a).mp hn).trans ((hout b).mp hb).symm))
        rw [fin a ha,fout b hb]; exact Fin.castSucc_lt_last _
  · have hmc : c ∈ lam.val.cells \ nu.val.val.cells := by rw [hc]; exact mem_singleton_self _
    let a : lam.val.cells := ⟨c,(mem_sdiff.mp hmc).1⟩
    refine ⟨a,?_,?_⟩
    · exact fout a (mem_sdiff.mp hmc).2
    · intro b hb
      apply Subtype.ext
      apply (hout b).mp
      intro hin
      rw [fin b hin] at hb
      exact (Fin.castSucc_ne_last _) hb

private theorem restore_apply {d m : ℕ} {lam : Omega d (m+1)} (p : Smaller lam) (a : lam.val.cells) :
    (restoreMarked p).val a = if h : a.val ∈ p.1.val.val.cells then (p.2.val ⟨a.val,h⟩).castSucc else Fin.last d := rfl

private theorem smaller_ext {d m : ℕ} {lam : Omega d (m+1)} (p q : Smaller lam)
    (he : p.1 = q.1) (hv : ∀ c ha hb, p.2.val ⟨c,ha⟩ = q.2.val ⟨c,hb⟩) : p=q := by
  rcases p with ⟨nu,F⟩
  rcases q with ⟨mu,G⟩
  change nu = mu at he
  subst mu
  congr 1
  apply Subtype.ext
  funext c
  exact hv c.val c.property c.property

private theorem mem_remove_iff_not_last {d m : ℕ} {lam : Omega d (m+1)} (T : Marked lam)
    (a : lam.val.cells) : a.val ∈ (removeMarked T).val.val.cells ↔ T.val a ≠ Fin.last d := by
  rw [mem_removeMarked, and_iff_left a.property]
  exact (not_congr Subtype.ext_iff.symm).trans (not_congr (marked_cell_iff T a).symm)

private theorem restore_forget {d m : ℕ} {lam : Omega d (m+1)} (T : Marked lam) :
    restoreMarked (forgetMarked T) = T := by
  apply Subtype.ext
  funext a
  rw [restore_apply]
  by_cases ha : a.val ∈ (forgetMarked T).1.val.val.cells
  · rw [dif_pos ha]; rfl
  · rw [dif_neg ha]
    exact (not_not.mp (mt (mem_remove_iff_not_last T a).mpr ha)).symm

private theorem forget_restore {d m : ℕ} {lam : Omega d (m+1)} (p : Smaller lam) :
    forgetMarked (restoreMarked p) = p := by
  classical
  apply smaller_ext
  · apply Subtype.ext
    apply Subtype.ext
    apply YoungDiagram.ext
    ext c
    change c ∈ (removeMarked (restoreMarked p)).val.val.cells ↔ c ∈ p.1.val.val.cells
    by_cases hc : c ∈ lam.val.cells
    · rw [show c ∈ (removeMarked (restoreMarked p)).val.val.cells ↔ _ from
        mem_remove_iff_not_last (restoreMarked p) ⟨c,hc⟩,restore_apply]
      by_cases h : c ∈ p.1.val.val.cells
      · rw [dif_pos h]; exact ⟨fun _ => h, fun _ => Fin.castSucc_ne_last _⟩
      · rw [dif_neg h]; simp only [ne_self_iff_false]; exact (iff_false_intro h).symm
    · exact ⟨fun h => (hc ((removeMarked _).property h)).elim,fun h => (hc (p.1.property h)).elim⟩
  · intro c h₁ h₂
    apply Fin.ext
    change ((restoreMarked p).val ⟨c,_⟩).val = _
    rw [restore_apply,dif_pos h₂]
    rfl

/-- A semistandard tableau in d+1 letters containing exactly one largest letter
is equivalently a predecessor diagram together with a d-letter tableau on it. -/
noncomputable def markedTableauEquiv {d m : ℕ} (lam : Omega d (m+1)) :
    Marked lam ≃ Smaller lam :=
  ⟨forgetMarked,restoreMarked,restore_forget,forget_restore⟩

/-- Give the distinguished symbol weight one; all surviving letters keep their weights. -/
def erasedWeight {d : ℕ} (r : Fin d → ℂ) : Fin (d+1) → ℂ := Fin.lastCases 1 r

theorem marked_weight {d m : ℕ} (lam : Omega d (m+1)) (p : Smaller lam) (r : Fin d → ℂ) :
    (∏ a : lam.val.cells, erasedWeight r (((markedTableauEquiv lam).symm p).val a)) =
      ∏ a : p.1.val.val.cells, r (p.2.val a) := by
  classical
  let f (c : ℕ × ℕ) := if h : c ∈ p.1.val.val.cells then r (p.2.val ⟨c,h⟩) else 1
  have val (a : lam.val.cells) : erasedWeight r ((restoreMarked p).val a) = f a.val := by
    rw [restore_apply]
    by_cases h : a.val ∈ p.1.val.val.cells
    · simp only [dif_pos h,f,erasedWeight,Fin.lastCases_castSucc]
    · simp only [dif_neg h,f,erasedWeight,Fin.lastCases_last]
  calc
    _ = ∏ a : lam.val.cells, f a.val := Finset.prod_congr rfl fun a _ => val a
    _ = ∏ a ∈ lam.val.cells, f a := Finset.prod_attach _ _
    _ = ∏ a ∈ p.1.val.val.cells, f a := (Finset.prod_subset p.1.property fun a _ h => dif_neg h).symm
    _ = ∏ a : p.1.val.val.cells, f a.val := (Finset.prod_attach _ _).symm
    _ = _ := Finset.prod_congr rfl fun a _ => dif_pos a.property

end InterchangePort


open MFInterchange QAlgorithms.Schur Finset Matrix Polynomial
namespace InterchangePort
attribute [local instance] Classical.propDecidable

theorem diagonal_tableau_test {d n : ℕ} (lam : Omega d n) (r : Fin d → ℝ) :
    (∑ w : Fin n → Fin d, (∏ j, (r (w j) : ℂ)) * Pi lam w w) =
      (∑ T ∈ Finset.univ.filter (IsSemistandardFilling lam),
        ∏ a : lam.val.cells, (r (T a) : ℂ)) * (dimW lam : ℂ) := by
  classical
  have h17 := KWSpectrum.Estimator.eq_17 lam (Matrix.diagonal fun j => (r j : ℂ))
  have h20 := KWSpectrum.Estimator.eq_20 lam 1 (one_mem _) r
  simp only [Matrix.one_mul,star_one,Matrix.mul_one] at h20
  rw [h20] at h17
  have hR : ((MvPolynomial.eval r (schurPolynomial lam) : ℝ) : ℂ) =
      ∑ T ∈ Finset.univ.filter (IsSemistandardFilling lam), ∏ a, (r (T a) : ℂ) := by
    simp [schurPolynomial]
  rw [hR] at h17
  change _ = _ * (Module.finrank ℂ (spechtSpace lam) : ℂ)
  rw [← h17,Matrix.trace]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single x]
  · congr 1; simp [piKron,Matrix.diagonal_apply_eq]
  · intro y _ hy
    have hxy : ∃ i, x i ≠ y i := by simpa [funext_iff] using Ne.symm hy
    obtain ⟨i,hi⟩ := hxy
    rw [mul_eq_zero]
    left
    apply Finset.prod_eq_zero (mem_univ i)
    exact Matrix.diagonal_apply_ne _ hi
  · simp

def markedCount {ι : Type*} [Fintype ι] {d : ℕ} (w : ι → Fin (d+1)) :=
  (univ.filter fun i => w i = Fin.last d).card

private theorem monomial_eval {ι : Type*} [Fintype ι] {d : ℕ} (w : ι → Fin (d+1))
    (r : Fin d → ℝ) (t : ℝ) :
    (t : ℂ) ^ markedCount w * (∏ j, erasedWeight (fun i => (r i : ℂ)) (w j)) =
      ∏ j, ((Fin.lastCases t r (w j) : ℝ) : ℂ) := by
  classical
  have pow : (t : ℂ) ^ markedCount w =
      ∏ j : ι, if w j = Fin.last d then (t : ℂ) else 1 := by
    rw [markedCount,← Finset.prod_filter (fun j => w j = Fin.last d) (fun _ => (t : ℂ)),Finset.prod_const]
  rw [pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  induction w j using Fin.lastCases with
  | last => simp [erasedWeight]
  | cast k => simp [erasedWeight]

/-- The equality of the coefficients of one distinguished symbol in the
physical diagonal trace and the tableau expression for the Schur character. -/
theorem marked_trace_coeff {d m : ℕ} (lam : Omega d (m+1)) (r : Fin d → ℝ) :
    (∑ w : Fin (m+1) → Fin (d+1) with markedCount w = 1,
      (∏ j, erasedWeight (fun i => (r i : ℂ)) (w j)) * Pi (enlargeAlphabet lam) w w) =
    (∑ T ∈ (univ.filter (IsSemistandardFilling (enlargeAlphabet lam))).filter (fun T => markedCount T = 1),
      ∏ a, erasedWeight (fun i => (r i : ℂ)) (T a)) * (dimW (enlargeAlphabet lam) : ℂ) := by
  classical
  let weight {ι : Type} [Fintype ι] (w : ι → Fin (d+1)) := ∏ j, erasedWeight (fun i => (r i : ℂ)) (w j)
  let D := enlargeAlphabet lam
  let wordPoly : ℂ[X] := ∑ w : Fin (m+1) → Fin (d+1),
    Polynomial.monomial (markedCount w) (weight w * Pi D w w)
  let tabs := (univ.filter (IsSemistandardFilling D))
  let tabPoly : ℂ[X] := ∑ T ∈ tabs, Polynomial.monomial (markedCount T) (weight T * (dimW D : ℂ))
  have hpoly : wordPoly = tabPoly := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (f := fun k : ℕ => (k : ℂ)) Nat.cast_injective).mono
    rintro _ ⟨k,rfl⟩
    have h := diagonal_tableau_test D (Fin.lastCases (k : ℝ) r)
    rw [Finset.sum_mul] at h
    change Polynomial.eval (k : ℂ) wordPoly = Polynomial.eval (k : ℂ) tabPoly
    simp only [wordPoly,tabPoly,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
    have hx {ι : Type} [Fintype ι] (w : ι → Fin (d+1)) (z : ℂ) :
        weight w * z * (k : ℂ) ^ markedCount w = (∏ j, ((Fin.lastCases (k : ℝ) r (w j) : ℝ) : ℂ)) * z := by
      have hv := monomial_eval w r (k : ℝ)
      push_cast at hv
      rw [← hv]
      ring
    simp only [hx]
    exact h
  have eq := congrArg (fun p : ℂ[X] => p.coeff 1) hpoly
  simp only [wordPoly,tabPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial] at eq
  rw [Finset.sum_mul]
  simpa only [Finset.sum_filter,weight,D,tabs] using eq

end InterchangePort


open MFInterchange QAlgorithms.Schur Finset Matrix
namespace InterchangePort
attribute [local instance] Classical.propDecidable

theorem markedCount_one_iff {ι : Type*} [Fintype ι] {d : ℕ} (w : ι → Fin (d+1)) :
    markedCount w = 1 ↔ ∃! i, w i = Fin.last d := by
  simp [markedCount,Finset.card_eq_one_iff_existsUnique]

def insertMark {d m : ℕ} (i : Fin (m+1)) (x : Fin m → Fin d) : Fin (m+1) → Fin (d+1) :=
  i.insertNth (Fin.last d) (fun j => (x j).castSucc)

theorem insertMark_iff {d m : ℕ} (i : Fin (m+1)) (x : Fin m → Fin d) (j : Fin (m+1)) :
    insertMark i x j = Fin.last d ↔ j = i := by
  induction j using Fin.succAboveCases i with
  | x => simp [insertMark]
  | p k => simp [insertMark,Fin.succAbove_ne]

private theorem sum_filtered {α β : Type*} [Fintype α] [AddCommMonoid β] (p : α → Prop) [DecidablePred p] (f : α → β) :
    ∑ a ∈ univ.filter p, f a = ∑ a : Subtype p, f a :=
  Finset.sum_subtype _ (by simp) _

private noncomputable def markedWordEquiv (d m : ℕ) :
    {w : Fin (m+1) → Fin (d+1) // markedCount w = 1} ≃ Fin (m+1) × (Fin m → Fin d) := by
  classical
  let pick (w : {w : Fin (m+1) → Fin (d+1) // markedCount w = 1}) := ((markedCount_one_iff _).mp w.property).choose
  have pick_last (w : {w : Fin (m+1) → Fin (d+1) // markedCount w = 1}) : w.val (pick w) = Fin.last d := ((markedCount_one_iff _).mp w.property).choose_spec.1
  have pick_unique (w : {w : Fin (m+1) → Fin (d+1) // markedCount w = 1}) {j} (h : w.val j = Fin.last d) : j = pick w :=
    ((markedCount_one_iff _).mp w.property).choose_spec.2 j h
  let forget (w : {w : Fin (m+1) → Fin (d+1) // markedCount w = 1}) (j : Fin m) : Fin d :=
    ⟨(w.val ((pick w).succAbove j)).val,Fin.val_lt_last fun h => (pick w).succAbove_ne j (pick_unique w h)⟩
  let restore (p : Fin (m+1) × (Fin m → Fin d)) : {w : Fin (m+1) → Fin (d+1) // markedCount w = 1} :=
    ⟨insertMark p.1 p.2,(markedCount_one_iff _).mpr
      ⟨p.1,(insertMark_iff ..).mpr rfl,fun j hj => (insertMark_iff ..).mp hj⟩⟩
  refine ⟨fun w => (pick w,forget w),restore,?_,?_⟩
  · intro w
    apply Subtype.ext
    funext j
    induction j using Fin.succAboveCases (pick w) with
    | x => simpa [restore,insertMark] using (pick_last w).symm
    | p k => simp [restore,insertMark,forget]
  · rintro ⟨i,x⟩
    have hi : pick (restore (i,x)) = i := (pick_unique _ ((insertMark_iff i x i).mpr rfl)).symm
    apply Prod.ext hi
    funext j
    apply Fin.ext
    change ((insertMark i x) ((pick (restore (i,x))).succAbove j)).val = _
    rw [hi]; simp [insertMark]

private theorem mark_prod {d m : ℕ} (i : Fin (m+1)) (x : Fin m → Fin d) (r : Fin d → ℂ) :
    ∏ j, erasedWeight r (insertMark i x j) = ∏ j, r (x j) := by
  rw [Fin.prod_univ_succAbove _ i]
  simp [insertMark,erasedWeight]

/-- The diagonal submatrix in which register zero is occupied by a new,
distinguished symbol and the other registers use the original alphabet. -/
def markedCompression {d m : ℕ} (A : Op (d+1) (m+1)) : Op d m :=
  A.submatrix (insertMark 0) (insertMark 0)

theorem compressed_tableau_trace {d m : ℕ} (lam : Omega d (m+1)) (r : Fin d → ℝ) :
    ((m+1 : ℕ) : ℂ) * (∑ w : Fin m → Fin d, (∏ j, (r (w j) : ℂ)) *
      markedCompression (Pi (enlargeAlphabet lam)) w w) =
    (∑ nu ∈ minusSet lam, ∑ T ∈ univ.filter (IsSemistandardFilling nu),
      ∏ a, (r (T a) : ℂ)) * (dimW (enlargeAlphabet lam) : ℂ) := by
  classical
  let D := enlargeAlphabet lam
  let weight {ι : Type} [Fintype ι] (w : ι → Fin (d+1)) := ∏ j, erasedWeight (fun i => (r i : ℂ)) (w j)
  let wordTerm (w : Fin (m+1) → Fin (d+1)) := weight w * Pi D w w
  have hc := marked_trace_coeff lam r
  have hword : (∑ w : Fin (m+1) → Fin (d+1) with markedCount w = 1, wordTerm w) =
      ((m+1 : ℕ) : ℂ) * (∑ w : Fin m → Fin d, (∏ j, (r (w j) : ℂ)) * markedCompression (Pi D) w w) := by
    rw [sum_filtered]
    rw [← Equiv.sum_comp (markedWordEquiv d m).symm,Fintype.sum_prod_type]
    have he (i : Fin (m+1)) (w : Fin m → Fin d) :
        wordTerm (((markedWordEquiv d m).symm (i,w)).val) =
          (∏ j, (r (w j) : ℂ)) * markedCompression (Pi D) w w := by
      change (∏ j, erasedWeight _ (insertMark i w j)) * Pi D (insertMark i w) (insertMark i w) = _
      rw [mark_prod]
      apply congrArg (_ * ·)
      change Pi D (i.insertNth _ _) (i.insertNth _ _) = Pi D (Fin.insertNth 0 _ _) (Fin.insertNth 0 _ _)
      rw [inserted_zero i,perm_entries]
    simp_rw [he]
    simp
  have htab : (∑ T ∈ (univ.filter (IsSemistandardFilling D)).filter (fun T => markedCount T = 1), weight T) =
      ∑ nu ∈ minusSet lam, ∑ T ∈ univ.filter (IsSemistandardFilling nu), ∏ a, (r (T a) : ℂ) := by
    let F := fun T : D.val.cells → Fin (d+1) => IsSemistandardFilling D T ∧ ∃! a, T a = Fin.last d
    rw [Finset.filter_filter]
    simp_rw [markedCount_one_iff]
    change (∑ T ∈ univ.filter F, weight T) = _
    rw [sum_filtered]
    change (∑ T : Marked lam, weight T.val) = _
    rw [← Equiv.sum_comp (markedTableauEquiv lam).symm,Fintype.sum_sigma]
    simp_rw [show ∀ (nu : {nu : Omega d m // nu.val ≤ lam.val}) (T : {T : nu.val.val.cells → Fin d //
        IsSemistandardFilling nu.val T}), weight (((markedTableauEquiv lam).symm ⟨nu,T⟩).val) =
        ∏ a, (r (T.val a) : ℂ) from fun nu T => marked_weight lam ⟨nu,T⟩ _]
    change _ = ∑ nu ∈ univ.filter (fun nu : Omega d m => nu.val ≤ lam.val), _
    rw [sum_filtered]
    refine Finset.sum_congr rfl fun nu _ => ?_
    rw [sum_filtered]
  rw [← hword,← htab]
  exact hc

end InterchangePort


open MFInterchange QAlgorithms.Schur Finset Matrix
namespace InterchangePort

private theorem cast_word_perm {d m : ℕ} (g : Equiv.Perm (Fin m)) (x y : Fin m → Fin d) :
    P (d+1) g (fun j => (x j).castSucc) (fun j => (y j).castSucc) = P d g x y := by
  simp only [P,tensorPermutation,Matrix.of_apply,word_perm_iff,Fin.castSucc_inj]

theorem marked_perm {d m : ℕ} (p : Fin (m+1)) (g : Equiv.Perm (Fin m)) (x y : Fin m → Fin d) :
    P (d+1) (Equiv.Perm.decomposeFin.symm (p,g)) (insertMark 0 x) (insertMark 0 y) =
      if p = 0 then P d g x y else 0 := by
  simp only [insertMark,Fin.insertNth_zero',delete_zero_entry,cast_word_perm]
  induction p using Fin.cases with
  | zero => simp
  | succ k => simp

def extendPermutation {m : ℕ} (g : Equiv.Perm (Fin m)) := Equiv.Perm.decomposeFin.symm (0,g)

theorem extendPermutation_inv {m : ℕ} (g : Equiv.Perm (Fin m)) :
    (extendPermutation g)⁻¹ = extendPermutation g⁻¹ := by
  apply inv_eq_of_mul_eq_one_left
  ext j
  induction j using Fin.cases with
  | zero => simp [extendPermutation]
  | succ j => simp [extendPermutation]

/-- On the marked-letter submatrix only permutations fixing the distinguished
register survive. The group character is restricted along that stabilizer. -/
theorem compressed_projector {d m : ℕ} (lam : Omega d (m+1)) :
    markedCompression (Pi (enlargeAlphabet lam)) =
      ((dimW (enlargeAlphabet lam) : ℂ) / ((m+1).factorial : ℂ)) •
        ∑ g : Equiv.Perm (Fin m), spechtCharacter (enlargeAlphabet lam) (extendPermutation g⁻¹) • P d g := by
  classical
  ext x y
  change _ * (∑ σ : Equiv.Perm (Fin (m+1)), _ • tensorPermutation (d+1) (m+1) σ) _ _ = _
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  apply congrArg (((dimW (enlargeAlphabet lam) : ℂ) / ((m+1).factorial : ℂ)) * ·)
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,Fintype.sum_prod_type]
  change (∑ p : Fin (m+1), ∑ g : Equiv.Perm (Fin m),
    spechtCharacter (enlargeAlphabet lam) (Equiv.Perm.decomposeFin.symm (p,g))⁻¹ *
      P (d+1) _ (insertMark 0 x) (insertMark 0 y)) = _
  simp_rw [marked_perm]
  rw [Finset.sum_eq_single 0]
  · simp only [if_pos rfl,← extendPermutation_inv]; rfl
  · intro p _ hp; simp [hp]
  · simp

theorem insertMark_perm {d m : ℕ} (g : Equiv.Perm (Fin m)) (x : Fin m → Fin d) :
    insertMark 0 (x ∘ g) = insertMark 0 x ∘ extendPermutation g := by
  funext j
  induction j using Fin.cases with
  | zero => simp [insertMark,extendPermutation]
  | succ j => simp [insertMark,extendPermutation]

end InterchangePort

open MFInterchange Matrix Finset
namespace InterchangePort
variable {n d : ℕ}
theorem tensorPow_mul (g h : Matrix (Fin d) (Fin d) ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]

theorem tensorPow_adjoint (g : Matrix (Fin d) (Fin d) ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]

theorem tensorPow_one : tensorPow n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem tensorPow_unitary (g : Matrix (Fin d) (Fin d) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]

theorem perm_left (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (P d π * X) x y = X (x ∘ π) y := by
  classical
  have key (w : Fin n → Fin d) : x = w ∘ π.symm ↔ w = x ∘ π := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, key,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_unitary (π : Equiv.Perm (Fin n)) : P d π ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change P d π * (P d π)ᴴ = 1
  ext x y
  have h (z : Fin n → Fin d) : (z ∘ π) ∘ π.symm = z := by ext; simp
  rw [perm_left, Matrix.conjTranspose_apply]
  by_cases he : x = y <;> simp [P, QAlgorithms.Schur.tensorPermutation, h, Matrix.one_apply, he, eq_comm]

end InterchangePort


open MFInterchange Matrix Finset
namespace InterchangePort

noncomputable def wordContent {ι α : Type*} [Fintype ι] [DecidableEq α] (w : ι → α) : α →₀ ℕ :=
  ∑ i, Finsupp.single (w i) 1

theorem content_apply {ι α : Type*} [Fintype ι] [DecidableEq α] (w : ι → α) (a : α) :
    wordContent w a = Fintype.card {i // w i = a} := by
  classical
  simp [wordContent, Finsupp.finsetSum_apply, Finsupp.single_apply, Fintype.card_subtype]

theorem same_content_perm {ι α : Type*} [Fintype ι] [DecidableEq α] (w v : ι → α)
    (h : wordContent w = wordContent v) : ∃ π : Equiv.Perm ι, ∀ i, v (π i) = w i := by
  classical
  let E (a : α) : {i // w i = a} ≃ {i // v i = a} :=
    Fintype.equivOfCardEq (by rw [← content_apply,← content_apply,h])
  let π := (Equiv.sigmaFiberEquiv w).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv v))
  exact ⟨π, fun i => (E (w i) ⟨i,rfl⟩).property⟩

private abbrev Word (d n : ℕ) := Fin n → Fin d

private noncomputable def table {d n : ℕ} (p : Word d n × Word d n) :=
  wordContent (fun i => (p.2 i,p.1 i))

private theorem orbit_entry {d n : ℕ} (X : Op d n)
    (hper : ∀ (π : Equiv.Perm (Fin n)) (x y : Word d n), X (x ∘ π) (y ∘ π) = X x y)
    {p q : Word d n × Word d n} (he : table p = table q) : X p.1 p.2 = X q.1 q.2 := by
  obtain ⟨π,hπ⟩ := same_content_perm _ _ he
  have hx : q.1 ∘ π = p.1 := funext fun i => congrArg Prod.snd (hπ i)
  have hy : q.2 ∘ π = p.2 := funext fun i => congrArg Prod.fst (hπ i)
  simpa only [hx,hy] using hper π q.1 q.2

/-- The entries of a register-permutation invariant operator are determined
by its pairings against all tensor powers of arbitrary complex matrices. -/
theorem tensor_test_injective {d n : ℕ} (X : Op d n)
    (hper : ∀ (π : Equiv.Perm (Fin n)) (x y : Word d n), X (x ∘ π) (y ∘ π) = X x y)
    (htest : ∀ A : Matrix (Fin d) (Fin d) ℂ, (X * tensorPow n A).trace = 0) : X = 0 := by
  classical
  let f : MvPolynomial (Fin d × Fin d) ℂ :=
    ∑ p : Word d n × Word d n, MvPolynomial.monomial (table p) (X p.1 p.2)
  have hf : f = 0 := by
    apply MvPolynomial.funext
    intro z
    let A : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => z (i,j)
    have hm (p : Word d n × Word d n) :
        MvPolynomial.eval z (MvPolynomial.monomial (table p) (X p.1 p.2)) =
          X p.1 p.2 * ∏ i, A (p.2 i) (p.1 i) := by
      rw [table, wordContent, MvPolynomial.monomial_sum_index]
      have hx (a : Fin d × Fin d) : MvPolynomial.monomial (Finsupp.single a 1) (1:ℂ) = MvPolynomial.X a := rfl
      simp [hx, A]
    simpa only [f, map_sum, hm, Fintype.sum_prod_type, map_zero, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, tensorPow, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_comm z] using (show
      (∑ x : Word d n, ∑ y : Word d n, X x y * ∏ i, A (y i) (x i)) = 0 from htest A)
  ext x y
  let t := table (x,y)
  let s : Finset (Word d n × Word d n) := univ.filter fun q => table q = t
  have hne : s.Nonempty := ⟨(x,y),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have he := congrArg (MvPolynomial.coeff t) hf
  simp only [f, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_zero] at he
  have he' : (∑ p ∈ s, X p.1 p.2) = 0 := by
    simpa only [s, Finset.sum_filter, eq_comm] using he
  have hk : (∑ p ∈ s, X p.1 p.2) = (s.card : ℂ) * X x y := by
    calc
      _ = ∑ _p ∈ s, X x y := Finset.sum_congr rfl fun p hp =>
        orbit_entry X hper (mem_filter.mp hp).2
      _ = _ := by simp
  rw [hk] at he'
  exact (mul_eq_zero.mp he').resolve_left (by exact_mod_cast hne.card_pos.ne')
/-- Testing Hermitian arguments suffices. On the affine pencil H+zK the
pairing is polynomial in z and is zero on all the real natural numbers. -/
theorem hermitian_tensor_test {d n : ℕ} (X : Op d n)
    (h : ∀ A : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian → (X * tensorPow n A).trace = 0)
    (A : Matrix (Fin d) (Fin d) ℂ) : (X * tensorPow n A).trace = 0 := by
  classical
  let H := (realPart A : Matrix (Fin d) (Fin d) ℂ)
  let K := (imaginaryPart A : Matrix (Fin d) (Fin d) ℂ)
  have hH : H.IsHermitian := (realPart A).property
  have hK : K.IsHermitian := (imaginaryPart A).property
  let f : Polynomial ℂ := ∑ x : Word d n, ∑ y : Word d n, Polynomial.C (X x y) *
    ∏ i : Fin n, (Polynomial.C (H (y i) (x i)) + Polynomial.X * Polynomial.C (K (y i) (x i)))
  have eval (z : ℂ) : f.eval z = (X * tensorPow n (H + z • K)).trace := by
    simp [f, Polynomial.eval_finsetSum, Polynomial.eval_prod, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, tensorPow, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_comm z]
  have roots : Set.range (fun t : ℕ => (t:ℂ)) ⊆ {z | f.IsRoot z} := by
    rintro _ ⟨t,rfl⟩
    change f.eval (t:ℂ) = 0
    rw [eval]
    exact h _ (hH.add (hK.smul (by simp [IsSelfAdjoint])))
  have hf := f.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).mono roots)
  have hh := eval Complex.I
  rw [hf, Polynomial.eval_zero, show H + Complex.I • K = A from realPart_add_I_smul_imaginaryPart A] at hh
  exact hh.symm

end InterchangePort


open MFInterchange Matrix Finset
namespace InterchangePort

theorem comm_joint_actions {d n : ℕ} {X : Op d n} (h : X ∈ commJoint d n) :
    (∀ π : Equiv.Perm (Fin n), Commute X (P d π)) ∧
    (∀ U : Matrix.specialUnitaryGroup (Fin d) ℂ, Commute X (Q n U)) := by
  change ∀ g ∈ _, g * X = X * g at h
  have hp1 : P d (1 : Equiv.Perm (Fin n)) = 1 := by ext; rfl
  have hq1 : Q n (1 : Matrix.specialUnitaryGroup (Fin d) ℂ) = 1 := tensorPow_one
  constructor
  · intro π
    have he := h _ ⟨(1,π),rfl⟩
    change X * _ = _ * X
    simpa [hq1] using he.symm
  · intro U
    have he := h _ ⟨(U,1),rfl⟩
    change X * _ = _ * X
    simpa [hp1] using he.symm

private theorem tensorPow_scale {d n : ℕ} (z : ℂ) (U : Matrix (Fin d) (Fin d) ℂ) :
    tensorPow n (z • U) = z ^ n • tensorPow n U := by
  ext x y
  simp [tensorPow,Finset.prod_mul_distrib]

theorem comm_tensor_unitary {d n : ℕ} (hd : 0 < d) {X : Op d n}
    (h : ∀ V : Matrix.specialUnitaryGroup (Fin d) ℂ, Commute X (Q n V))
    (U : Matrix.unitaryGroup (Fin d) ℂ) : Commute X (tensorPow n U.val) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (U.val.det) hd
  have hn : ‖z‖ ^ d = 1 := by
    rw [← norm_pow, hz]
    exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.property)
  have hn1 : ‖z‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one hd.ne').mp (by simpa using hn)
  have hz0 : z ≠ 0 := fun he => by simp [he] at hn1
  have hu : z⁻¹ • U.val ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change (z⁻¹ • U.val) * (z⁻¹ • U.val)ᴴ = 1
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      (show U.val * U.valᴴ = 1 from U.property.2)]
    have he : star (z⁻¹) * z⁻¹ = 1 := by
      change (starRingEnd ℂ) (z⁻¹) * z⁻¹ = 1
      rw [Complex.conj_mul',norm_inv,hn1]
      norm_num
    rw [he,one_smul]
  have hdet : (z⁻¹ • U.val).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ← hz, inv_mul_cancel₀ (pow_ne_zero _ hz0)]
  let V : Matrix.specialUnitaryGroup (Fin d) ℂ := ⟨_,⟨hu,hdet⟩⟩
  have hh := (h V).smul_right (z^n)
  change Commute X (z ^ n • tensorPow n (z⁻¹ • U.val)) at hh
  rwa [← tensorPow_scale, smul_smul,mul_inv_cancel₀ hz0,one_smul] at hh

private theorem tensor_diag {d n : ℕ} (v : Fin d → ℂ) :
    tensorPow n (Matrix.diagonal v) = Matrix.diagonal (fun w : Fin n → Fin d => ∏ i, v (w i)) := by
  classical
  ext x y
  by_cases e : x=y
  · subst y; simp [tensorPow]
  · have he : ∃ i, x i ≠ y i := by simpa [funext_iff] using e
    obtain ⟨i,hi⟩ := he
    rw [Matrix.diagonal_apply_ne _ e]
    apply Finset.prod_eq_zero (mem_univ i)
    exact Matrix.diagonal_apply_ne _ hi

theorem zero_of_joint_diagonal {d n : ℕ} (hd : 0 < d) (X : Op d n)
    (hX : X ∈ commJoint d n) (hz : ∀ x, X x x = 0) : X = 0 := by
  classical
  obtain ⟨hP,hU⟩ := comm_joint_actions hX
  apply tensor_test_injective X
  · intro π x y
    have he := congrFun₂ (hP π).eq x (y ∘ π)
    have key : (y ∘ π) ∘ π.symm = y := by ext; simp
    rw [perm_left] at he
    simpa only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply,key,
      mul_ite, mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using he.symm
  apply hermitian_tensor_test X
  intro A hA
  let U := hA.eigenvectorUnitary
  have hc := (comm_tensor_unitary hd hU U).eq
  rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← tensorPow_mul, ← tensorPow_mul]
  change (X * (tensorPow n U.val * _ * tensorPow n (U.val)ᴴ)).trace = 0
  rw [← tensorPow_adjoint]
  change (X * (tensorPow n U.val * _ * (tensorPow n U.val)ᴴ)).trace = 0
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc (tensorPow n U.val) X,
    Matrix.trace_mul_cycle, (show (tensorPow n U.val)ᴴ * tensorPow n U.val = 1 from
      (tensorPow_unitary U.val U.property).1), Matrix.one_mul, tensor_diag]
  simp [Matrix.trace,Matrix.diag,Matrix.mul_diagonal,hz]
end InterchangePort


open MFInterchange QAlgorithms.Schur Finset Matrix
namespace InterchangePort

/-- Word monomials classify word orbits. Real entries of a diagonal test
matrix suffice, by multivariate polynomial uniqueness on a product of infinite sets. -/
theorem diagonal_weights_determine {d m : ℕ} (X : Op d m)
    (hperm : ∀ (g : Equiv.Perm (Fin m)) w, X (w ∘ g) (w ∘ g) = X w w)
    (h : ∀ r : Fin d → ℝ, ∑ w : Fin m → Fin d, (∏ j, (r (w j) : ℂ)) * X w w = 0) (w : Fin m → Fin d) :
    X w w = 0 := by
  classical
  let p : MvPolynomial (Fin d) ℂ := ∑ v : Fin m → Fin d, MvPolynomial.monomial (wordContent v) (X v v)
  have hp : p = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro z hz
    choose r hr using fun j => hz j (Set.mem_univ _)
    have he : z = fun j => (r j : ℂ) := funext fun j => (hr j).symm
    subst z
    have ev (v : Fin m → Fin d) : MvPolynomial.eval (fun j => (r j : ℂ))
        (MvPolynomial.monomial (wordContent v) (X v v)) = (∏ j, (r (v j) : ℂ)) * X v v := by
      rw [wordContent,MvPolynomial.monomial_sum_index]
      have hx (j : Fin d) : MvPolynomial.monomial (Finsupp.single j 1) (1 : ℂ) = MvPolynomial.X j := rfl
      simp [hx,mul_comm]
    simpa only [p,map_sum,ev,map_zero] using h r
  let s := univ.filter (fun v : Fin m → Fin d => wordContent v = wordContent w)
  have hs : s.Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have eq := congrArg (MvPolynomial.coeff (wordContent w)) hp
  simp only [p,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,MvPolynomial.coeff_zero] at eq
  have eq' : (∑ v ∈ s, X v v) = 0 := by simpa only [s,Finset.sum_filter,eq_comm] using eq
  have hor (v) (hv : v ∈ s) : X v v = X w w := by
    obtain ⟨g,hg⟩ := same_content_perm _ _ (mem_filter.mp hv).2
    have he : w ∘ g = v := funext hg
    simpa only [he] using hperm g w
  rw [Finset.sum_congr rfl hor,Finset.sum_const,nsmul_eq_mul] at eq'
  exact (mul_eq_zero.mp eq').resolve_left (by exact_mod_cast hs.card_pos.ne')

end InterchangePort


open MFInterchange QAlgorithms.Schur Matrix Finset
open scoped ComplexOrder
namespace InterchangePort

private theorem tensor_perm {d n : ℕ} (U : Matrix.specialUnitaryGroup (Fin d) ℂ)
    (σ : Equiv.Perm (Fin n)) : Q n U * P d σ = P d σ * Q n U := by
  classical
  ext x y
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, of_apply, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h (z : Fin n → Fin d) : x = z ∘ σ.symm ↔ z = x ∘ σ := by
    constructor
    · intro e; subst x; ext i; simp
    · rintro rfl; ext i; simp
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold Q tensorPow
  simp only [of_apply, Function.comp_apply]
  exact (Equiv.prod_comp σ (fun i => (U : Matrix _ _ ℂ) (x i) (y (σ.symm i)))).symm.trans
    (by simp)


private theorem comm_perm_of_entries {d m : ℕ} {X : Op d m}
    (h : ∀ (π : Equiv.Perm (Fin m)) x y, X (x ∘ π) (y ∘ π) = X x y)
    (π : Equiv.Perm (Fin m)) : Commute X (P d π) := by
  change X * P d π = P d π * X
  ext x y
  rw [perm_left]
  have he := h π x (y ∘ π.symm)
  have ey : (y ∘ π.symm) ∘ π = y := by funext i; simp
  rw [ey] at he
  simpa only [Matrix.mul_apply,P,tensorPermutation,Matrix.of_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] using he.symm

private theorem joint_of_comm {d m : ℕ} {X : Op d m}
    (hP : ∀ π : Equiv.Perm (Fin m), Commute X (P d π))
    (hQ : ∀ U : Matrix.specialUnitaryGroup (Fin d) ℂ, Commute X (Q m U)) : X ∈ commJoint d m := by
  change ∀ g ∈ _, g * X = X * g
  rintro _ ⟨⟨U,π⟩,rfl⟩
  exact ((hQ U).mul_right (hP π)).eq.symm

theorem dimW_ne {d m : ℕ} (nu : Omega d m) : (dimW nu : ℂ) ≠ 0 := by
  have hp := KWSpectrum.Estimator.eq_2_4_projections nu
  intro h
  apply hp.1
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  change ((Pi nu)ᴴ * Pi nu).trace = 0
  rw [show (Pi nu)ᴴ = Pi nu from hp.2.1,show Pi nu * Pi nu = Pi nu from hp.2.2.1,
    isotypic_dimension,h,mul_zero]

private noncomputable def diagonalMoment {d m : ℕ} (r : Fin d → ℝ) : Op d m →ₗ[ℂ] ℂ where
  toFun A := ∑ w : Fin m → Fin d, (∏ j, (r (w j) : ℂ)) * A w w
  map_add' A B := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' z A := by simp [Finset.mul_sum,mul_left_comm]

theorem compressed_branch {d m : ℕ} (hd : 0 < d) (lam : Omega d (m+1)) :
    ((m+1 : ℕ) : ℂ) • markedCompression (Pi (enlargeAlphabet lam)) =
      ∑ nu ∈ minusSet lam, ((dimW (enlargeAlphabet lam) : ℂ) / (dimW nu : ℂ)) • Pi nu := by
  classical
  let D := enlargeAlphabet lam
  let M := markedCompression (Pi D)
  let c (nu : Omega d m) : ℂ := (dimW D : ℂ) / dimW nu
  let B : Op d m := ∑ nu ∈ minusSet lam, c nu • Pi nu
  let X : Op d m := ((m+1 : ℕ) : ℂ) • M - B
  have hM (π : Equiv.Perm (Fin m)) (x y : Fin m → Fin d) : M (x ∘ π) (y ∘ π) = M x y := by
    change Pi D (insertMark 0 (x ∘ π)) (insertMark 0 (y ∘ π)) = _
    rw [insertMark_perm,insertMark_perm,perm_entries]
    rfl
  have hm : M ∈ commJoint d m := by
    apply joint_of_comm (comm_perm_of_entries hM)
    intro U
    change Commute (markedCompression (Pi (enlargeAlphabet lam))) (Q m U)
    rw [compressed_projector]
    apply Commute.smul_left
    apply Commute.sum_left
    intro g _
    exact (show Commute (P d g) (Q m U) from (tensor_perm U g).symm).smul_left _
  have hb : B ∈ commJoint d m := by
    apply Submodule.sum_mem
    intro nu _
    apply Submodule.smul_mem
    have hp := KWSpectrum.Estimator.eq_2_4_projections nu
    exact joint_of_comm hp.2.2.2.2.2.2.1 (fun U => hp.2.2.2.2.2.1 U.val)
  have hx : X ∈ commJoint d m := Submodule.sub_mem _ (Submodule.smul_mem _ _ hm) hb
  have hor (g : Equiv.Perm (Fin m)) (w : Fin m → Fin d) : X (w ∘ g) (w ∘ g) = X w w := by
    have he := congrFun₂ ((comm_joint_actions hx).1 g).eq w (w ∘ g)
    have key : (w ∘ g) ∘ g.symm = w := by funext i; simp
    rw [perm_left] at he
    simpa only [Matrix.mul_apply,P,tensorPermutation, Matrix.of_apply,key,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',mem_univ,if_true] using he.symm
  apply sub_eq_zero.mp
  apply zero_of_joint_diagonal hd X hx
  apply diagonal_weights_determine X hor
  intro r
  change diagonalMoment r (((m+1 : ℕ) : ℂ) • M - B) = 0
  rw [map_sub,map_smul,sub_eq_zero]
  have left := compressed_tableau_trace lam r
  change ((m+1 : ℕ) : ℂ) * diagonalMoment r M = _ at left
  rw [smul_eq_mul,left]
  change _ = diagonalMoment r (∑ nu ∈ minusSet lam, c nu • Pi nu)
  rw [map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun nu _ => ?_
  rw [map_smul,smul_eq_mul]
  change _ = c nu * (∑ w, (∏ j, (r (w j) : ℂ)) * Pi nu w w)
  rw [diagonal_tableau_test]
  dsimp only [c]
  field_simp [dimW_ne nu]
  rfl

end InterchangePort


open MFInterchange QAlgorithms.Schur Finset Matrix
namespace InterchangePort

private theorem faithful_entry {k m : ℕ} (w : Fin m → Fin k) (hw : Function.Injective w)
    (f : Equiv.Perm (Fin m) → ℂ) (g : Equiv.Perm (Fin m)) :
    (∑ h : Equiv.Perm (Fin m), f h⁻¹ • P k h) (w ∘ g) w = f g := by
  classical
  have test (h : Equiv.Perm (Fin m)) : w ∘ g = w ∘ h.symm ↔ h = g⁻¹ := by
    constructor
    · intro he
      have hh : g = h.symm := Equiv.ext fun j => hw (congrFun he j)
      rw [hh]; rfl
    · rintro rfl; rfl
  simp [Matrix.sum_apply,P,tensorPermutation,test,mul_ite]

private theorem faithful_character_branch {k m : ℕ} (hk : 0 < k) (hkm : m ≤ k)
    (lam : Omega k (m+1)) (g : Equiv.Perm (Fin m)) :
    spechtCharacter lam (extendPermutation g) = ∑ nu ∈ minusSet lam, spechtCharacter nu g := by
  classical
  let w (i : Fin m) : Fin k := i.castLE hkm
  have hw : Function.Injective w := fun i j h => Fin.ext (congrArg (fun x : Fin k => x.val) h)
  let D := enlargeAlphabet lam
  have he := congrFun₂ (compressed_branch hk lam) (w ∘ g) w
  rw [compressed_projector] at he
  simp only [Matrix.smul_apply, Matrix.sum_apply,smul_eq_mul] at he
  have parent : (∑ x : Equiv.Perm (Fin m),
      spechtCharacter D (extendPermutation x⁻¹) * P k x (w ∘ g) w) =
      spechtCharacter D (extendPermutation g) := by
    simpa only [Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul] using
      faithful_entry w hw (fun s => spechtCharacter D (extendPermutation s)) g
  rw [parent] at he
  have child (nu : Omega k m) : Pi nu (w ∘ g) w =
      ((dimW nu : ℂ) / (m.factorial : ℂ)) * spechtCharacter nu g := by
    change _ * (∑ s : Equiv.Perm (Fin m), spechtCharacter nu s⁻¹ • P k s) _ _ = _
    rw [faithful_entry w hw]
    rfl
  simp_rw [child] at he
  have pos : (dimW D : ℂ) ≠ 0 := dimW_ne D
  have fac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have n1 : ((m : ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have simpl (nu : Omega k m) : ((dimW D : ℂ) / (dimW nu : ℂ)) *
      (((dimW nu : ℂ) / (m.factorial : ℂ)) * spechtCharacter nu g) =
      ((dimW D : ℂ) / (m.factorial : ℂ)) * spechtCharacter nu g := by field_simp [dimW_ne nu]
  change ((m+1 : ℕ) : ℂ) * ((dimW D : ℂ) / ((m+1).factorial : ℂ) * spechtCharacter D (extendPermutation g)) =
    ∑ nu ∈ (minusSet lam : Finset (Omega k m)), ((dimW D : ℂ) / dimW nu) * (((dimW nu : ℂ) / (m.factorial : ℂ)) * spechtCharacter nu g) at he
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,simpl,← Finset.mul_sum] at he
  apply mul_left_cancel₀ (div_ne_zero pos fac)
  convert! he using 1 <;> first | rfl | (field_simp <;> rfl)

private theorem smaller_height {d m : ℕ} {lam : Omega d (m+1)} {D : YoungDiagram} (h : D ≤ lam.val) :
    D.colLen 0 ≤ d := by
  refine le_trans ?_ lam.property.2
  by_contra! he
  have hc := h (YoungDiagram.mem_iff_lt_colLen.mpr he : (lam.val.colLen 0,0) ∈ D)
  exact Nat.lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp hc)

theorem restricted_character {d m : ℕ} (hd : 0 < d) (lam : Omega d (m+1)) (g : Equiv.Perm (Fin m)) :
    spechtCharacter lam (extendPermutation g) = ∑ nu ∈ minusSet lam, spechtCharacter nu g := by
  classical
  let k := d+m
  have hdk : d ≤ k := Nat.le_add_right _ _
  let L : Omega k (m+1) := ⟨lam.val,lam.property.1,lam.property.2.trans hdk⟩
  have h := faithful_character_branch (hd.trans_le hdk) (Nat.le_add_left _ _) L g
  change spechtCharacter L (extendPermutation g) = _
  rw [h]
  apply Finset.sum_bij
    (fun nu hn => (⟨nu.val,nu.property.1,smaller_height (lam := lam) (mem_filter.mp hn).2⟩ : Omega d m))
  · intro nu hn
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hn).2⟩
  · intro a _ b _ h
    exact Subtype.ext (congrArg (fun t : Omega d m => t.val) h)
  · intro nu hn
    refine ⟨⟨nu.val,nu.property.1,nu.property.2.trans hdk⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hn).2⟩,rfl⟩
  · exact fun _ _ => rfl

end InterchangePort
open MFInterchange
theorem solution (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) (i : Fin (m + 1)) (lam : Omega d (m + 1)) :
    ptrace i (Pi lam) = ∑ ν ∈ minusSet lam, ((dimV lam : ℂ) / (dimV ν : ℂ)) • Pi ν := InterchangePort.branch_trace i lam (InterchangePort.restricted_character (by omega) lam)
