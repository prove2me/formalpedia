-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.sdp_bose
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:36.866988+00:00
-- url     : https://prove2.me/submissions/a7b97455-efe8-4d6d-b1c4-e01bc9efe10a

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
noncomputable section
open QAlgorithms Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace PartialTraceFidelity
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
private theorem proj_le {P : Matrix I I ℂ} (hp : Pᴴ=P) (pp : P*P=P) : P≤1 := by
  apply Matrix.le_iff.mpr
  have pos := posSemidef_conjTranspose_mul_self (1-P)
  rwa [conjTranspose_sub,conjTranspose_one,hp,show (1-P)*(1-P)=1-P by noncomm_ring [pp]] at pos

/-- Left polar factor for a rectangular matrix, including singular Gram matrices. -/
theorem left_factor (X : Matrix I J ℂ) :
    let R := CFC.sqrt (X*Xᴴ)
    ∃ W : Matrix I J ℂ, R*W=X ∧ X*Wᴴ=R ∧ W*Wᴴ≤1 ∧ Wᴴ*W≤1 := by
  intro R
  have rr : R*R=X*Xᴴ := CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg
  have H : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  let U := H.eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℂ _ U
  let d := H.eigenvalues
  let diag (f : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (f i:ℂ))
  let j i := (d i)⁻¹
  let p i : ℝ := if d i=0 then 0 else 1
  let L := T (diag j)
  let P := T (diag p)
  have spec : R=T (diag d) := H.spectral_theorem
  have mult (f g : I → ℝ) : T (diag f)*T (diag g)=T (diag (fun i => f i*g i)) := by
    rw [← map_mul]; simp [diag,diagonal_mul_diagonal]
  have herm (f : I → ℝ) : (T (diag f))ᴴ=T (diag f) := by
    change star (T (diag f))=_
    rw [← map_star]; simp [diag,Matrix.star_eq_conjTranspose]
  have rl : R*L=P := by
    rw [spec]; dsimp only [L,P]; rw [mult]; congr 2; funext i
    by_cases h : d i=0 <;> simp [p,j,h]
  have hl : Lᴴ=L := herm j
  have hp : Pᴴ=P := herm p
  have lr : L*R=P := by simpa only [conjTranspose_mul,hl,hp,H.eq] using congrArg Matrix.conjTranspose rl
  have act (f : I → ℝ) (hf : ∀ i,d i=0 → f i=0) : P*T (diag f)=T (diag f) := by
    dsimp only [P]; rw [mult]; congr 2; funext i
    by_cases h : d i=0 <;> simp [p,h,hf]
  have pr : P*R=R := by rw [spec]; exact act d (fun _ h => h)
  have pl : P*L=L := act j (fun i hi => by simp [j,hi])
  have pp : P*P=P := act p (fun i hi => by simp [p,hi])
  let W := L*X
  have gram : W*Wᴴ=P := by
    dsimp [W]; rw [conjTranspose_mul,show Lᴴ=L from herm j]
    calc
      _ = L*(X*Xᴴ)*L := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← rr,← Matrix.mul_assoc,lr,pr,rl]
  have px : P*X=X := by
    have h : (1-P)*(X*Xᴴ)=0 := by rw [← rr,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,pr,sub_self,Matrix.zero_mul]
    have h' := (mul_self_mul_conjTranspose_eq_zero X (1-P)).mp h
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm] at h'
  have rwx : R*W=X := by change R*(L*X)=_; rw [← Matrix.mul_assoc,rl,px]
  have pw : P*W=W := by change P*(L*X)=_; rw [← Matrix.mul_assoc,pl]
  have rp : R*P=R := by simpa only [conjTranspose_mul,hl,hp,H.eq] using congrArg Matrix.conjTranspose pr
  refine ⟨W,rwx,?_,by rw [gram]; exact proj_le hp pp,proj_le (by simp) ?_⟩
  · calc
      X*Wᴴ = R*(W*Wᴴ) := by rw [← Matrix.mul_assoc,rwx]
      _ = _ := by rw [gram,rp]
  · calc
      _ = Wᴴ*((W*Wᴴ)*W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gram,pw]
private lemma trace_positive {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0≤(A*B).trace.re := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hb.mul_mul_conjTranspose_same X).trace_nonneg).1

private lemma trace_bounded {A Z : Matrix I I ℂ} (h : A≤1) (hz : Z.PosSemidef) :
    (A*Z).trace.re ≤ Z.trace.re := by
  have hp := trace_positive (Matrix.le_iff.mp h) hz
  simpa [Matrix.sub_mul] using hp

private lemma trace_cross (W V : Matrix I J ℂ) (hw : W*Wᴴ≤1) (hv : V*Vᴴ≤1)
    {Z : Matrix I I ℂ} (hz : Z.PosSemidef) : (W*Vᴴ*Z).trace.re ≤ Z.trace.re := by
  have pos := trace_positive (posSemidef_self_mul_conjTranspose (W-V)) hz
  have eq : (V*Wᴴ*Z).trace.re = (W*Vᴴ*Z).trace.re := by
    have h := congrArg (fun M : Matrix I I ℂ => M.trace.re)
      (show (W*Vᴴ*Z)ᴴ = Z*V*Wᴴ by simp [hz.1.eq,Matrix.mul_assoc])
    simpa only [Matrix.trace_conjTranspose,RCLike.star_def,Complex.conj_re,
      trace_mul_comm Z (V*Wᴴ),Matrix.mul_assoc] using h.symm
  simp only [conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re,eq] at pos
  linarith [trace_bounded hw hz,trace_bounded hv hz]

lemma root_eq {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    rootFidelity A B = (CFC.sqrt (CFC.sqrt A*B*CFC.sqrt A)).trace.re := by
  have h : (CFC.sqrt A).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have pos := hb.mul_mul_conjTranspose_same (CFC.sqrt A)
  rw [h.eq] at pos
  unfold rootFidelity
  have hA : cfc Real.sqrt A = CFC.sqrt A := by rw [CFC.sqrt_eq_real_sqrt A ha.nonneg,cfcₙ_eq_cfc]
  rw [hA,CFC.sqrt_eq_real_sqrt _ pos.nonneg,cfcₙ_eq_cfc]

/-- Any common purification amplitudes give a lower bound on root fidelity. -/
theorem overlap_le_root (X Y : Matrix I J ℂ) :
    (X*Yᴴ).trace.re ≤ rootFidelity (X*Xᴴ) (Y*Yᴴ) := by
  let R := CFC.sqrt (X*Xᴴ)
  have hR : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  let B := R*Y
  have gram : B*Bᴴ = R*(Y*Yᴴ)*R := by simp [B,conjTranspose_mul,hR.eq,Matrix.mul_assoc]
  obtain ⟨W,hX,_,hW,_⟩ := left_factor X
  obtain ⟨V,hY,_,hV,_⟩ := left_factor B
  let Z := CFC.sqrt (B*Bᴴ)
  have hZ : Z.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have adj : Bᴴ=Vᴴ*Z := by simpa only [conjTranspose_mul,show (CFC.sqrt (B*Bᴴ))ᴴ=Z from hZ.1.eq] using (congrArg Matrix.conjTranspose hY).symm
  have eq : (X*Yᴴ).trace=(W*Vᴴ*Z).trace := by
    calc
      _ = (R*W*Yᴴ).trace := by rw [show R*W=X from hX]
      _ = (W*(Yᴴ*R)).trace := by rw [Matrix.mul_assoc,trace_mul_comm]; simp [Matrix.mul_assoc]
      _ = _ := by rw [show Yᴴ*R=Bᴴ by simp [B,hR.eq],adj,Matrix.mul_assoc]
  rw [root_eq (posSemidef_self_mul_conjTranspose X) (posSemidef_self_mul_conjTranspose Y),eq]
  change _ ≤ (CFC.sqrt (R*(Y*Yᴴ)*R)).trace.re
  rw [← gram]
  exact trace_cross W V hW hV hZ
/-- A pair of subnormalized amplitudes attains the fidelity, with the second
Gram matrix dominated by the specified second argument. -/
theorem overlap_witness {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ X Y : Matrix I I ℂ,X*Xᴴ=A ∧ Y*Yᴴ≤B ∧ (X*Yᴴ).trace.re=rootFidelity A B := by
  let X := CFC.sqrt A
  let S := CFC.sqrt B
  have hx : X.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hs : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have xx : X*X=A := CFC.sqrt_mul_sqrt_self _ ha.nonneg
  have ss : S*S=B := CFC.sqrt_mul_sqrt_self _ hb.nonneg
  let F := X*S
  obtain ⟨W,_,eq,_,bound⟩ := left_factor F
  refine ⟨X,S*Wᴴ,by rw [hx.eq,xx],?_,?_⟩
  · have h := (Matrix.le_iff.mp bound).mul_mul_conjTranspose_same S
    apply Matrix.le_iff.mpr
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hs.eq,ss,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc] using h
  · have gg : F*Fᴴ=X*B*X := by simp only [F,conjTranspose_mul,hs.eq,hx.eq,Matrix.mul_assoc,← Matrix.mul_assoc S S,ss]
    have tr := congrArg (fun M : Matrix I I ℂ => M.trace.re) eq
    rw [root_eq ha hb]
    rw [gg] at tr
    have cc := congrArg (fun M : Matrix I I ℂ => M.trace.re)
      (show (F*Wᴴ)ᴴ=W*S*X by simp only [F,conjTranspose_mul,conjTranspose_conjTranspose,hx.eq,hs.eq,Matrix.mul_assoc])
    simp only [trace_conjTranspose,RCLike.star_def,Complex.conj_re] at cc
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hs.eq]
    rw [trace_mul_comm X (W*S),← cc]
    exact tr

end PartialTraceFidelity
end
noncomputable section
open QAlgorithms Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace SymmetryResource
variable {O : Type*} [Fintype O] [DecidableEq O]
private lemma density_le_one {O : Type*} [Fintype O] [DecidableEq O] {A : Matrix O O ℂ}
    (hp : A.PosSemidef) (ht : A.trace = 1) : A ≤ 1 := by
  let H := hp.1
  let V := H.eigenvectorUnitary.val
  let e := H.eigenvalues
  have spec : A = V * diagonal (fun i => (e i : ℂ)) * Vᴴ := H.spectral_theorem
  have un : V * Vᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have he : ∑ i, e i = 1 := by
    simpa [e,H,Complex.re_sum] using congrArg Complex.re (hp.1.trace_eq_sum_eigenvalues.symm.trans ht)
  have cap i : e i ≤ 1 := (Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq he
  have pd : (diagonal (fun i => ((1-e i : ℝ):ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr; intro i; exact_mod_cast sub_nonneg.mpr (cap i)
  have eq : diagonal (fun i => ((1-e i : ℝ):ℂ)) = 1 - diagonal (fun i => (e i:ℂ)) := by
    ext i j; by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  have hc := pd.mul_mul_conjTranspose_same V
  rwa [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,un,← spec] at hc

theorem compact_states : IsCompact {A : Matrix O O ℂ | IsDensityMatrix A} := by
  have closed : IsClosed {A : Matrix O O ℂ | IsDensityMatrix A} := by
    change IsClosed ({A : Matrix O O ℂ | A.PosSemidef} ∩ {A | A.trace=1})
    have pos : {A : Matrix O O ℂ | A.PosSemidef} = Set.Ici 0 := by
      ext; exact Matrix.nonneg_iff_posSemidef.symm
    rw [pos]
    exact isClosed_Ici.inter (isClosed_eq continuous_id.matrix_trace continuous_const)
  apply (isCompact_closedBall (0 : Matrix O O ℂ) 1).of_isClosed_subset closed
  intro A hA
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg A hA.1.nonneg).mpr (density_le_one hA.1 hA.2)

theorem fidelity_continuous {A : Matrix O O ℂ} (ha : A.PosSemidef) :
    ContinuousOn (fun B : Matrix O O ℂ => rootFidelity A B ^ 2) {B | IsDensityMatrix B} := by
  let R := cfc Real.sqrt A
  have rpos : 0≤R := by
    change 0 ≤ cfc Real.sqrt A
    rw [← cfcₙ_eq_cfc,← CFC.sqrt_eq_real_sqrt A ha.nonneg]
    exact CFC.sqrt_nonneg _
  have rh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp rpos).1
  have pos (B : Matrix O O ℂ) (hb : IsDensityMatrix B) : 0≤R*B*R := by
    simpa only [rh.eq] using (hb.1.mul_mul_conjTranspose_same R).nonneg
  have cont : ContinuousOn (fun B : Matrix O O ℂ => CFC.sqrt (R*B*R)) {B | IsDensityMatrix B} :=
    CFC.continuousOn_sqrt.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      (fun B hB => pos B hB)
  have tr := continuous_id.matrix_trace.continuousOn.comp cont (Set.mapsTo_univ _ _)
  apply ((Complex.continuous_re.comp_continuousOn tr).pow 2).congr
  intro B hb
  unfold rootFidelity
  change (cfc Real.sqrt (R*B*R)).trace.re^2 = (CFC.sqrt (R*B*R)).trace.re^2
  rw [CFC.sqrt_eq_real_sqrt _ (pos B hb),cfcₙ_eq_cfc]

theorem partial_state {R S : Type*} [Fintype R] [Fintype S]
    {A : Matrix (R×S) (R×S) ℂ} (hA : IsDensityMatrix A) : IsDensityMatrix (traceLeft A) := by
  have eq : traceLeft A = ∑ i : R,A.submatrix (Prod.mk i) (Prod.mk i) := by
    ext k l; simp [traceLeft,Matrix.sum_apply]
  refine ⟨eq ▸ posSemidef_sum _ (fun i _ => hA.1.submatrix _),?_⟩
  change (∑ k, ∑ j, A (j,k) (j,k)) = 1
  rw [Finset.sum_comm,← Fintype.sum_prod_type (fun z : R × S => A z z)]
  exact hA.2

end SymmetryResource
end
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace SymmetryResource
variable {G R S R' S' : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
  [Fintype R'] [Fintype S'] [DecidableEq R'] [DecidableEq S']
  [Nonempty R] [Nonempty S] [Nonempty R'] [Nonempty S']
local notation:max "M" A:arg => Matrix A A ℂ
private theorem compact_ext {Q : M (R×S) → Prop} (hq : IsCompact {X | Q X})
    (hd : ∀ X,Q X → IsDensityMatrix X) : IsCompact {Y | Extension Q Y} := by
  have eq : {Y | Extension Q Y} = traceLeft '' {X | Q X} := by
    ext Y; constructor
    · exact fun ⟨_,h⟩ => h
    · rintro ⟨X,hX,rfl⟩
      exact ⟨partial_state (hd X hX),X,hX,rfl⟩
  rw [eq]
  apply hq.image
  apply continuous_matrix; intro i j
  change Continuous (fun X : M (R×S) => ∑ k,X (k,i) (k,j))
  exact continuous_finsetSum _ (fun k _ => continuous_apply_apply _ _)

theorem compact_se (U : G → M (R×S)) : IsCompact {Y | SE U Y} := by
  apply compact_ext (hd := fun _ h => h.1)
  have eq : {X | Sym U X} = {X : M (R×S) | IsDensityMatrix X} ∩ ⋂ g, {X | X=U g*X*(U g)ᴴ} := by
    ext; simp [QAlgorithms.Papers.Independent.Extend50.P47.Sym]
  rw [eq]; apply compact_states.inter_right
  exact isClosed_iInter fun g => isClosed_eq continuous_id ((continuous_const.mul continuous_id).mul continuous_const)

theorem compact_bse [Fintype G] (U : G → M (R×S)) : IsCompact {Y | BSE U Y} := by
  apply compact_ext (hd := fun _ h => h.1)
  let P := symmetryControlAverage U
  change IsCompact ({X | IsDensityMatrix X} ∩ {X | X=P*X*P})
  exact compact_states.inter_right (isClosed_eq continuous_id ((continuous_const.mul continuous_id).mul continuous_const))

theorem se_exists (U : G → Matrix.unitaryGroup (R×S) ℂ) :
    ∃ σ, SE (fun g => (U g).val) σ := by
  let d : ℝ := Fintype.card (R×S)
  let X : M (R×S) := (d⁻¹:ℝ) • 1
  have dx : IsDensityMatrix X := by
    have dp : 0<d := by dsimp [d]; positivity
    refine ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr dp.le),?_⟩
    simp [X,Matrix.trace_smul,d,Complex.real_smul,smul_eq_mul] <;> field_simp
  refine ⟨traceLeft X,partial_state dx,X,⟨dx,?_⟩,rfl⟩
  intro g
  simp [X,Matrix.mul_smul,Matrix.smul_mul,show (U g).val*(U g).valᴴ=1 from Unitary.coe_mul_star_self _]

theorem greatest {X : Type*} [Fintype X] [DecidableEq X] (A : M X) (ha : IsDensityMatrix A)
    (Q : M X → Prop) (compact : IsCompact {Y | Q Y}) (ne : ∃ Y,Q Y) (dens : ∀ Y,Q Y → IsDensityMatrix Y) :
    ∃ Y, Q Y ∧ IsGreatest (symmetryFidelityValues A Q) (rootFidelity A Y^2) := by
  obtain ⟨Y,hY,hmax⟩ := compact.exists_isMaxOn ne ((fidelity_continuous ha.1).mono (fun Y h => dens Y h))
  refine ⟨Y,hY,⟨⟨Y,hY,rfl⟩,?_⟩⟩
  rintro v ⟨Z,hZ,rfl⟩
  exact hmax hZ

end SymmetryResource
end
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
namespace SymmetryResource
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "M" A => Matrix A A ℂ
variable {G : Type*} [Fintype G] [Group G]
theorem group_projector (U : G →* Matrix.unitaryGroup A ℂ) :
    let P := symmetryControlAverage (fun g => (U g).val)
    Pᴴ=P ∧ P*P=P := by
  intro P
  let D : ℂ := Fintype.card G
  have nz : D ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have mult (g h) : (U g).val*(U h).val=(U (g*h)).val := by rw [map_mul]; rfl
  have inv (g) : (U g).valᴴ=(U g⁻¹).val := by rw [map_inv]; rfl
  have fixed g : (U g).val*P=P := by
    change (U g).val*(D⁻¹ • ∑ h,(U h).val)=_
    rw [Matrix.mul_smul,Matrix.mul_sum]; simp_rw [mult]
    exact congrArg (D⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun h => (U h).val))
  constructor
  · dsimp only [P,symmetryControlAverage]
    rw [conjTranspose_smul,conjTranspose_sum]; simp_rw [inv]
    have eq : (∑ x, (U x⁻¹).val) = ∑ x,(U x).val := Equiv.sum_comp (Equiv.inv G) (fun h => (U h).val)
    rw [eq]; simp
  · change (D⁻¹ • ∑ h,(U h).val)*P=P
    rw [Matrix.smul_mul,Matrix.sum_mul]; simp_rw [fixed]
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    simp [D]

end SymmetryResource
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace SymmetryResource
variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
local notation:max "M" A:arg => Matrix A A ℂ

private theorem gram_rows {J : Type*} [Fintype J] (X Y : Matrix S J ℂ) :
    fromRows X Y * (fromRows X Y)ᴴ = fromBlocks (X*Xᴴ) (X*Yᴴ) (Y*Xᴴ) (Y*Yᴴ) := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul_fromCols]

private theorem block_upper {A B T : M S} (h : (fromBlocks A Tᴴ T B).PosSemidef) :
    T.trace.re ≤ rootFidelity A B := by
  let D := fromBlocks A Tᴴ T B
  let C := CFC.sqrt D
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*Cᴴ=D := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ h.nonneg
  have eq := gram_rows C.toRows₁ C.toRows₂
  rw [fromRows_toRows,cc] at eq
  obtain ⟨hA,hT,_,hB⟩ := fromBlocks_inj.mp eq
  have v := PartialTraceFidelity.overlap_le_root C.toRows₁ C.toRows₂
  rw [← hA,← hB,← hT,trace_conjTranspose] at v
  exact v

private theorem block_attain {A B : M S} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ T : M S,(fromBlocks A Tᴴ T B).PosSemidef ∧ T.trace.re=rootFidelity A B := by
  obtain ⟨X,Y,xx,yy,eq⟩ := PartialTraceFidelity.overlap_witness ha hb
  let C := CFC.sqrt (B-Y*Yᴴ)
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*Cᴴ=B-Y*Yᴴ := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ (Matrix.le_iff.mp yy).nonneg
  have first := posSemidef_self_mul_conjTranspose (fromRows X Y)
  have rest := posSemidef_self_mul_conjTranspose (fromRows (0:M S) C)
  rw [gram_rows,xx] at first
  rw [gram_rows,cc] at rest
  have pos := first.add rest
  simp only [conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,fromBlocks_add,add_zero,add_sub_cancel,add_sub_cancel_left] at pos
  refine ⟨Y*Xᴴ,?_,?_⟩
  · simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using pos
  · have e := congrArg (fun K : M S => K.trace.re) (conjTranspose_mul X Yᴴ)
    simp only [trace_conjTranspose,conjTranspose_conjTranspose,RCLike.star_def,Complex.conj_re] at e
    exact e.symm.trans eq

theorem state_sdp_max {A : M S} (ha : IsDensityMatrix A) (Q : M S → Prop)
    (dens : ∀ X,Q X → IsDensityMatrix X) (compact : IsCompact {Y | Q Y})
    (ne : ∃ Y,Q Y) :
    ∃ v,IsGreatest (rootValues A (Q)) v ∧ IsGreatest (stateSDP A Q) v := by
  obtain ⟨Y,hy,hmax⟩ := greatest A ha Q compact ne dens
  have maxRoot (Z : M S) (hz : Q Z) : rootFidelity A Z ≤ rootFidelity A Y := by
    have le := hmax.2 (show rootFidelity A Z^2 ∈ symmetryFidelityValues A (Q) from ⟨Z,hz,rfl⟩)
    have nonneg : 0 ≤ rootFidelity A Y := by
      rw [PartialTraceFidelity.root_eq ha.1 (dens Y hy).1]
      exact (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).trace_nonneg).1
    nlinarith
  refine ⟨_,⟨⟨Y,hy,rfl⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨Z,hZ,rfl⟩; exact maxRoot Z hZ
  · obtain ⟨T,hT,e⟩ := block_attain ha.1 (dens Y hy).1
    exact ⟨T,Y,(dens Y hy).1,(dens Y hy).2,hy,hT,e.symm⟩
  · rintro _ ⟨T,W,_,_,hW,hT,rfl⟩
    exact (block_upper hT).trans (maxRoot W hW)

theorem feasible_state_projector {P : M S} (ph : Pᴴ=P) (pp : P*P=P) (hn : P≠0) :
    ∃ Y, Bose P Y := by
  have hp : P.PosSemidef := by simpa only [ph,pp] using posSemidef_self_mul_conjTranspose P
  have nz := mt hp.trace_eq_zero_iff.mp hn
  have tr := Complex.nonneg_iff.mp hp.trace_nonneg
  have realtr : (P.trace.re : ℂ)=P.trace := Complex.ext rfl tr.2
  have rne : P.trace.re ≠ 0 := by intro h; apply nz; rw [← realtr,h]; simp
  let X := P.trace.re⁻¹ • P
  have hx : IsDensityMatrix X := by
    refine ⟨hp.smul (inv_nonneg.mpr tr.1),?_⟩
    simp [X,Matrix.trace_smul,Complex.real_smul,realtr,nz]
  refine ⟨X,hx,?_⟩
  simp [X,Matrix.mul_smul,Matrix.smul_mul,pp]

theorem empty_state_sdp (A : M S) : stateSDP A (Bose (0:M S)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨T,W,_,ht,⟨_,h⟩,_,_⟩
  simp at h
  simp [h] at ht

variable {G : Type*} [Nonempty S]
theorem sym_exists (U : G → Matrix.unitaryGroup S ℂ) :
    ∃ σ, QAlgorithms.Papers.Independent.Extend50.P47.Sym (fun g => (U g).val) σ := by
  let d : ℝ := Fintype.card S
  let X : M S := (d⁻¹:ℝ) • 1
  have dx : IsDensityMatrix X := by
    have dp : 0<d := by dsimp [d]; positivity
    refine ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr dp.le),?_⟩
    simp [X,Matrix.trace_smul,d,Complex.real_smul,smul_eq_mul] <;> field_simp
  refine ⟨X,dx,?_⟩
  intro g
  simp [X,Matrix.mul_smul,Matrix.smul_mul,show (U g).val*(U g).valᴴ=1 from Unitary.coe_mul_star_self _]


theorem state_sym_compact (U : G → M S) :
    IsCompact {X | QAlgorithms.Papers.Independent.Extend50.P47.Sym U X} := by
  have eq : {X | QAlgorithms.Papers.Independent.Extend50.P47.Sym U X} =
      {X : M S | IsDensityMatrix X} ∩ ⋂ g, {X | X=U g*X*(U g)ᴴ} := by
    ext; simp [QAlgorithms.Papers.Independent.Extend50.P47.Sym]
  rw [eq]; apply compact_states.inter_right
  exact isClosed_iInter fun g => isClosed_eq continuous_id ((continuous_const.mul continuous_id).mul continuous_const)

theorem state_bose_compact (P : M S) : IsCompact {X | Bose P X} := by
  change IsCompact ({X | IsDensityMatrix X} ∩ {X | X=P*X*P})
  exact compact_states.inter_right (isClosed_eq continuous_id ((continuous_const.mul continuous_id).mul continuous_const))
end SymmetryResource
end
noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P47

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Manifold ContDiff

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P60 (Mat)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

variable {G S R P T A B C D R2 S2 : Type*}

variable [Fintype G] [Group G] [DecidableEq G]

variable [Fintype S] [DecidableEq S] [Nonempty S]

variable [Fintype R] [DecidableEq R] [Nonempty R]

variable [Fintype P] [DecidableEq P] [Nonempty P]

variable [Fintype T] [DecidableEq T] [Nonempty T]

variable [Fintype A] [DecidableEq A] [Nonempty A]

variable [Fintype B] [DecidableEq B] [Nonempty B]

variable [Fintype C] [DecidableEq C] [Nonempty C]

variable [Fintype D] [DecidableEq D] [Nonempty D]

variable [Fintype R2] [DecidableEq R2] [Nonempty R2]

variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

/-- PDF p.18, (142). Source correction: the Bose problem has an attained
maximum when its projector is nonzero; otherwise the SDP is infeasible. -/
theorem _root_.solution [Nonempty S] (U : G →* Matrix.unitaryGroup S ℂ) (rho : Mat S)
    (hrho : IsDensityMatrix rho) :
    (symmetryControlAverage (fun g => (U g : Mat S)) ≠ 0 → ∃ v,
      IsGreatest (rootValues rho (Bose (symmetryControlAverage (fun g => (U g : Mat S))))) v ∧
      IsGreatest (stateSDP rho (Bose (symmetryControlAverage (fun g => (U g : Mat S))))) v) ∧
    (symmetryControlAverage (fun g => (U g : Mat S)) = 0 →
      stateSDP rho (Bose (symmetryControlAverage (fun g => (U g : Mat S)))) = ∅) := by
  constructor
  · intro h
    apply SymmetryResource.state_sdp_max hrho _ (fun _ w => w.1)
    · exact SymmetryResource.state_bose_compact _
    · exact SymmetryResource.feasible_state_projector (SymmetryResource.group_projector U).1
        (SymmetryResource.group_projector U).2 h
  · intro h
    rw [h]
    exact SymmetryResource.empty_state_sdp rho

end QAlgorithms.Papers.Independent.Extend50.P47

end
