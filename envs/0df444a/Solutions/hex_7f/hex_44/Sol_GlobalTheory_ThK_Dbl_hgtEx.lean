-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.hgtEx
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:24:35.227593+00:00
-- url     : https://prove2.me/submissions/6f6558db-43a9-4c8f-beb8-718c1b77f67d

import Definitions.hex_39.hex_8c.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtIntOf
import Definitions.hex_ce.hex_61.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CartanBound2
import Definitions.hex_19.hex_68.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtInt
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_67.hex_d6.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_infiniteAdeleRing_of_numberField_field
import Theorems.hex_88.hex_ed.Thm_GlobalTheory_Doubling_IwasawaOf_continuous_hgtOf
import Theorems.hex_59.hex_ec.Thm_GlobalTheory_Doubling_IwasawaOf_hgtOf_mul
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_Doubling_continuous_absE
import Theorems.hex_f7.hex_bc.Thm_GlobalTheory_Doubling_continuous_blkGL
import Theorems.hex_8f.hex_cd.Thm_GlobalTheory_Doubling_hgtOf_pos
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_Doubling_iwasawaOf_of_isCompact
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf
import Theorems.hex_49.hex_0a.Thm_GlobalTheory_Doubling_t2Space_tensorProduct_finiteExtension
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_ThK_Dbl_Hgt_isPar_iff
import Theorems.hex_e7.hex_32.Thm_GlobalTheory_ThK_Dbl_Hgt_isStab2_stab2
import Theorems.hex_af.hex_50.Thm_GlobalTheory_ThK_Dbl_Hgt_iwasawa2
import Theorems.hex_b5.hex_17.Thm_GlobalTheory_ThK_Dbl_St_exists_section
import Theorems.hex_e5.hex_66.Thm_GlobalTheory_ThK_Dbl_St_isCompact_latHat
import Theorems.hex_7c.hex_d2.Thm_GlobalTheory_ThK_Dbl_St_isCompact_of_units
import Theorems.hex_a2.hex_d0.Thm_GlobalTheory_ThK_Dbl_St_vec_bound
import Theorems.hex_25.hex_26.Thm_PositivityTheory_ThKG_Tow_Levi_piInf_cA
import Theorems.hex_ab.hex_1d.Thm_PositivityTheory_ThKG_Tow_Levi_piInf_incl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (L : Submodule (𝓞 E) (Fin n → E))
section Lemmas
variable {σ Q L} {a : GL (Fin n) (AF F ⊗[F] E)}
variable [Submodule.IsLattice E L]
end Lemmas
end GlobalTheory.Doubling
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Hgt
open scoped Matrix TensorProduct NNReal
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl GlobalTheory.WeilM
open GlobalTheory.CompanionTheory.IwaDbl.FrameCore
open Formalism.UG (cT bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
theorem hgtEx_core {B : Base F E} (hB : B.IsGood σ) {r s : ℕ} (hY : Y.IsHerm σ B r s ∨ Y.IsSkew σ B r s)
    (hK : IsCompact (stab2 σ Y B : Set (G2 σ Y))) :
    (∃ K a, IsStab2 (σ := σ) (Y := Y) B K ∧ IsHgt K a ∧ Continuous a ∧ ∀ x, 0 < a x) ∧
    ∃ e : UA σ Y.J × UA σ Y.J →* G2 σ Y, Continuous e ∧ ∀ h h', IsEmb h h' (e (h, h')) := by
  have := isTopologicalRing_tens (F := F) (E := E) (R := AF F)
  have := t2Space_adeleRing' (F := F)
  have := t2Space_tensorProduct_finiteExtension (F := F) (E := E) (R := AF F)
  have hI := iwasawaOf_of_isCompact (ν := absE F E) continuous_subtype_val continuous_absE hK (iwasawa2 hB hY)
  refine ⟨⟨_, fun x => hgtOf (Equiv.refl _) (UG (cA σ) (dbl (incM F Y.J))).subtype (absE F E) (stab2 σ Y B) x, isStab2_stab2 B,
    ⟨fun x => ?_, fun p t hp k hk => ?_⟩,
    NNReal.continuous_coe.comp (hI.continuous_hgtOf continuous_subtype_val continuous_absE hK), fun x => hgtOf_pos x⟩,
    emb2 σ Y, ((continuous_blkGL _).comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _, fun _ _ => rfl⟩
  · obtain ⟨p, h⟩ := iwasawa2 hB hY x
    exact ⟨p, leviOf _ _ p, isPar_iff.2 ⟨mem_siegelOf.1 p.2, rfl⟩, h⟩
  · obtain ⟨h1, h2⟩ := isPar_iff.1 hp
    have := hI.hgtOf_mul ⟨p, mem_siegelOf.2 h1⟩ hk
    rw [show t = leviOf (Equiv.refl _) (UG (cA σ) (dbl (incM F Y.J))).subtype ⟨p, mem_siegelOf.2 h1⟩ from Units.ext h2.symm]
    exact congrArg NNReal.toReal this
end GlobalTheory.ThK.Dbl.Hgt
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped Matrix TensorProduct NNReal
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling GlobalTheory.WeilM Hgt
theorem hgtEx_of (hK : Stab2Cpt) : HgtEx := fun F E _ _ _ _ _ σ B n Y r s hB hY =>
  hgtEx_core hB hY (hK F E σ B n Y r s hB hY _ (isStab2_stab2 B))
end GlobalTheory.ThK.Dbl
end
end
section
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
end GeneralLinearIntegers
end GlobalTheory.Grow
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.St
open PositivityTheory.ThKG.Tow
open scoped TensorProduct Matrix Pointwise RestrictedProduct
open NumberField IsDedekindDomain Topology Filter GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
attribute [local instance] ae_ring ae_t2 ae_smul
theorem fin_bound (X : Spc F E n) (hX : X.L.IsLattice E) (i j : Fin n) :
    ∃ C : Set (AE F E), IsCompact C ∧ ∀ M : Matrix (Fin n) (Fin n) (AE F E),
      (∀ y ∈ latHat X, M *ᵥ y ∈ latHat X) → eF F • M i j ∈ C := by
  obtain ⟨C, hC, h⟩ := vec_bound X hX (Pi.single j 1)
  refine ⟨(fun z => z i) '' C, hC.image (continuous_apply i), fun M hM => ⟨_, h M hM, ?_⟩⟩
  have : incV F (Pi.single j 1 : Fin n → E) = Pi.single j 1 := funext fun k => by
    by_cases hk : k = j
    · subst hk; simp [incV]
    · simp [incV, hk]
  rw [this, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  rfl
end GlobalTheory.ThK.Dbl.St
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.St
open PositivityTheory.ThKG.Tow
open scoped TensorProduct Matrix Pointwise RestrictedProduct
open NumberField IsDedekindDomain Topology Filter GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
theorem cartan_bound {n : ℕ} {M θ : Matrix (Fin n) (Fin n) ℂ} (h : IsCartan M θ) :
    ∃ R : ℝ, ∀ A : Matrix (Fin n) (Fin n) ℂ, Aᵀ * M * A.map star = M → Commute A θ → ∀ i j, ‖A i j‖ ≤ R := by
  let Q : (Fin n → ℂ) → ℝ := fun x => ((θ *ᵥ x) ⬝ᵥ M *ᵥ star x).re
  have hQ : Continuous Q := Complex.continuous_re.comp
    ((continuous_const.matrix_mulVec continuous_id).dotProduct (continuous_const.matrix_mulVec continuous_star))
  have hom : ∀ (t : ℝ) x, Q (t • x) = t ^ 2 * Q x := fun t x => by
    simp only [Q, star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, Complex.smul_re,
      smul_eq_mul]
    ring
  obtain ⟨c, hc, hle⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_forall_le' hQ.continuousOn (a := 0)
    fun x hx => h.2.2 x (by rintro rfl; simp at hx)
  have low : ∀ x, c * ‖x‖ ^ 2 ≤ Q x := fun x => by
    by_cases hx : x = 0
    · subst hx; simp [Q]
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h1 := hle (‖x‖⁻¹ • x) (by simp [norm_smul, hn.ne'])
      have h2 : Q x = ‖x‖ ^ 2 * Q (‖x‖⁻¹ • x) := by rw [← hom, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      rw [h2, mul_comm]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  refine ⟨∑ j, √(Q (Pi.single j 1) / c), fun A hA hc' i j => ?_⟩
  have inv : ∀ x, Q (A *ᵥ x) = Q x := fun x => by
    have e1 : star (A *ᵥ x) = A.map star *ᵥ star x := by
      ext k; simp [Matrix.mulVec, dotProduct]
    have e2 : θ *ᵥ A *ᵥ x = A *ᵥ θ *ᵥ x := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc'.eq]
    have e3 : (A *ᵥ θ *ᵥ x) ⬝ᵥ M *ᵥ A.map star *ᵥ star x = (θ *ᵥ x) ⬝ᵥ (Aᵀ * M * A.map star) *ᵥ star x := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (θ *ᵥ x) Aᵀ,
        Matrix.vecMul_transpose]
    simp only [Q]
    rw [e1, e2, e3, hA]
  have h1 : ‖A i j‖ ≤ ‖A *ᵥ Pi.single j 1‖ := by
    have := norm_le_pi_norm (A *ᵥ Pi.single j 1) i
    rwa [Matrix.mulVec_single_one] at this ⊢
  have h2 : ‖A *ᵥ Pi.single j 1‖ ≤ √(Q (Pi.single j 1) / c) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hc, mul_comm, ← inv]
    exact low _
  exact h1.trans (h2.trans (Finset.single_le_sum (f := fun j => √(Q (Pi.single j 1) / c))
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ j)))
end GlobalTheory.ThK.Dbl.St
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Tow St
open scoped Pointwise
theorem cartan_bound2 {n : ℕ} {M θ : Matrix (Fin n) (Fin n) ℂ} (h : IsCartan M θ) :
    ∃ R : ℝ, ∀ A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ, Aᵀ * dbl M * A.map star = dbl M →
      Commute A (Matrix.fromBlocks θ 0 0 (-θ)) → ∀ i j, ‖A i j‖ ≤ R := by
  let e := (finSumFinEquiv (m := n) (n := n)).symm
  have c : IsCartan ((dbl M).submatrix e e) ((Matrix.fromBlocks θ 0 0 (-θ)).submatrix e e) := by
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · simp [Matrix.fromBlocks_multiply, h.1]
    · rw [Matrix.transpose_submatrix, ← Matrix.submatrix_map, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      have : θᵀ * M * θ.map (starRingEnd ℂ) = M := h.2.1
      simp [dbl, Matrix.fromBlocks_transpose, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply, Matrix.map_neg, this]
    · obtain ⟨y, z, rfl⟩ : ∃ y z, x = Sum.elim y z ∘ e := ⟨x ∘ e.symm ∘ .inl, x ∘ e.symm ∘ .inr, by
        ext i; obtain ⟨j, rfl⟩ := e.symm.surjective i; cases j <;> simp⟩
      have q : ∀ v, 0 ≤ ((θ *ᵥ v) ⬝ᵥ M *ᵥ star v).re := fun v => by
        by_cases hv : v = 0
        · simp [hv]
        · exact (h.2.2 v hv).le
      have : ((Matrix.fromBlocks θ 0 0 (-θ)).submatrix e e *ᵥ Sum.elim y z ∘ e) ⬝ᵥ (dbl M).submatrix e e *ᵥ star (Sum.elim y z ∘ e) =
          (θ *ᵥ y) ⬝ᵥ M *ᵥ star y + (θ *ᵥ z) ⬝ᵥ M *ᵥ star z := by
        rw [show star (Sum.elim y z ∘ e) = Sum.elim (star y) (star z) ∘ e by
          ext i; obtain ⟨j, rfl⟩ := e.symm.surjective i; cases j <;> simp]
        simp [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, comp_equiv_dotProduct_comp_equiv, dbl, Matrix.fromBlocks_mulVec,
          Matrix.neg_mulVec]
      rw [this, Complex.add_re]
      by_cases hy : y = 0
      · exact add_pos_of_nonneg_of_pos (q y) (h.2.2 z fun hz => hx (by simp [hy, hz]))
      · exact add_pos_of_pos_of_nonneg (h.2.2 y hy) (q z)
  obtain ⟨R, hR⟩ := cartan_bound c
  refine ⟨R, fun A h1 h2 i j => ?_⟩
  simpa using hR (A.submatrix e e) (by
    rw [Matrix.transpose_submatrix, ← Matrix.submatrix_map, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h1])
    (by rw [Commute, SemiconjBy, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h2.eq]) (e.symm i) (e.symm j)
end GlobalTheory.ThK.Dbl
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Tow St
open scoped Pointwise
attribute [local instance] ae_ring ae_t2 ae_smul
theorem stab2Cpt : Stab2Cpt := by
  intro F E _ _ _ _ _ σ B n Y r s hB hY K hK
  obtain ⟨hL, c, c0, hc⟩ : Y.L.IsLattice E ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ w, IsCartan (c • Y.J.map (B.emb w).1) (Y.θ w) :=
    hY.elim (fun h => ⟨h.lat, 1, one_ne_zero, fun w => by simpa using h.cartan w⟩) fun h => ⟨h.lat, _, Complex.I_ne_zero, h.cartan⟩
  obtain ⟨Φ, hΦ, eΦ⟩ := exists_section hB.cm B.emb
  choose C hC h using fin_bound (F := F) Y hL
  choose R hR using fun w => cartan_bound2 (hc w)
  have hD : IsCompact (Φ '' Set.univ.pi fun w => Metric.closedBall (0 : ℂ) (R w)) :=
    (isCompact_univ_pi fun w => isCompact_closedBall _ _).image hΦ
  have hm : Continuous fun g : G2 σ Y => mat2 g := Units.continuous_val.comp continuous_subtype_val
  have hp : ∀ w, Continuous (piInf (B.emb w)) := fun w => GlobalTheory.Grow.continuous_infEmb_compInf F w (B.emb w)
  have cc : Continuous (cA (F := F) σ) := IsModuleTopology.continuous_of_linearMap (cA (F := F) σ).toLinearMap
  have cl := (isCompact_latHat Y hL.fg).isClosed
  have key : ∀ k ∈ K, mat2 k ∈ Set.univ.pi fun i => Set.univ.pi fun j =>
      (Φ '' Set.univ.pi fun w => Metric.closedBall (0 : ℂ) (R w)) + C (Sum.elim id id i) (Sum.elim id id j) := fun k hk i _ j _ => by
    obtain ⟨k1, k2⟩ := (hK k).1 hk
    rw [eΦ (mat2 k i j)]
    refine Set.add_mem_add ⟨_, fun w _ => ?_, rfl⟩ ?_
    · rw [mem_closedBall_zero_iff]
      refine hR w ((mat2 k).map (piInf (B.emb w))) ?_ (k1 w) i j
      have e := congrArg (fun X => c • Matrix.map X (piInf (B.emb w)))
        (show (mat2 k)ᵀ * dbl (incM F Y.J) * (mat2 k).map (cA σ) = dbl (incM F Y.J) from k.2)
      have d : c • (dbl (incM F Y.J)).map (piInf (B.emb w)) = dbl (c • Y.J.map (B.emb w).1) := by
        ext (a | a) (b | b) <;> simp [dbl, incM, Levi.piInf_incl]
      have d2 : ((mat2 k).map (cA σ)).map (piInf (B.emb w)) = ((mat2 k).map (piInf (B.emb w))).map star :=
        Matrix.ext fun a b => Levi.piInf_cA hB.cm _ _
      simp only [Matrix.map_mul] at e
      rwa [← Matrix.smul_mul, ← Matrix.mul_smul, d, d2] at e
    · have a := fun y hy => k2 y 0 hy (zero_mem _) k (.inl rfl)
      have b := fun y hy => k2 0 y (zero_mem _) hy k (.inl rfl)
      rw [← Matrix.fromBlocks_toBlocks (mat2 k)] at a b
      simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero, zero_add] at a b
      rcases i with i | i <;> rcases j with j | j
      exacts [h i j _ fun y hy => (a y hy).1, h i j _ fun y hy => (b y hy).1, h i j _ fun y hy => (a y hy).2,
        h i j _ fun y hy => (b y hy).2]
  refine isCompact_of_units _ (isClosed_eq (((Units.continuous_val.matrix_transpose).matrix_mul continuous_const).matrix_mul
      (Units.continuous_val.matrix_map cc)) continuous_const) _ ?_ _
    (isCompact_univ_pi fun i => isCompact_univ_pi fun j => hD.add (hC _ _)) fun k hk => ⟨key k hk, key _ (inv_mem hk)⟩
  rw [show (K : Set (G2 σ Y)) = {k | _} from Set.ext hK]
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  simp only [Set.setOf_and, Set.setOf_forall]
  have v : ∀ {f : G2 σ Y → G2 σ Y}, Continuous f → ∀ z, IsClosed ({k | (mat2 (f k) *ᵥ z) ∘ Sum.inl ∈ latHat Y} ∩
      {k | (mat2 (f k) *ᵥ z) ∘ Sum.inr ∈ latHat Y}) := fun hf z =>
    have t := (hm.comp hf).matrix_mulVec (continuous_const (y := z))
    (cl.preimage (continuous_pi fun i => (continuous_apply _).comp t)).inter
      (cl.preimage (continuous_pi fun i => (continuous_apply _).comp t))
  exact (isClosed_iInter fun w => isClosed_eq ((hm.matrix_map (hp w)).matrix_mul continuous_const)
      (continuous_const.matrix_mul (hm.matrix_map (hp w)))).inter
    (isClosed_iInter fun z => isClosed_iInter fun z' => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      (v continuous_id _).inter (v continuous_inv _))
end GlobalTheory.ThK.Dbl
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
theorem solution : HgtEx := by
  exact hgtEx_of stab2Cpt
