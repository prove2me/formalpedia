-- Prove2me | solution 1 for GlobalTheory.T.normSq_thetaLocalDatum_at_twistPlace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:19:15.75533+00:00
-- url     : https://prove2.me/submissions/a702dc55-491f-44f6-87c1-47493f1137b6

import Mathlib
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormSqThetaLocalDatumAtTwistPlace
import Definitions.hex_0e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepExactNS
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_f5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormSqThetaLocalDatumAtTwistPlaceStatement
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_db.hex_99.Thm_GlobalTheory_PlaceCoord_isCoord_mapCo
import Theorems.hex_27.hex_3b.Thm_GlobalTheory_PlaceIsometry_char_mul_conj
import Theorems.hex_80.hex_ca.Thm_GlobalTheory_PlaceIsometry_eq_zero_of_eq_mul
import Theorems.hex_50.hex_4e.Thm_GlobalTheory_PlaceIsometry_exists_pair_ne_one
import Theorems.hex_3e.hex_46.Thm_GlobalTheory_PlaceIsometry_exists_section
import Theorems.hex_4d.hex_e4.Thm_GlobalTheory_PlaceIsometry_heisO_eigen
import Theorems.hex_1c.hex_d1.Thm_GlobalTheory_PlaceIsometry_integral_waves
import Theorems.hex_e1.hex_ef.Thm_GlobalTheory_PlaceIsometry_isHalf_sub
import Theorems.hex_02.hex_44.Thm_GlobalTheory_PlaceIsometry_symplO_sub_right
import Theorems.hex_92.hex_e6.Thm_GlobalTheory_PlaceTensor_base_std
import Theorems.hex_db.hex_65.Thm_GlobalTheory_PlaceTensor_base_theta
import Theorems.hex_6e.hex_b5.Thm_GlobalTheory_PlaceTensor_onHalf_eq_pull
import Theorems.hex_fd.hex_7f.Thm_GlobalTheory_PlaceTensor_restrictedTensorBasePoint_norm_sq
import Theorems.hex_27.hex_14.Thm_GlobalTheory_SplitScalar_heisO_add_of_orth
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_SplitScalar_infPart_splitIdem
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_57.hex_e7.Thm_GlobalTheory_SplitScalar_symplO_eq_zero
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable
import Theorems.hex_3d.hex_3e.Thm_GlobalTheory_T_conjugatePlaceBoundedMatrix_from_conjugateHalfHomLattice
import Theorems.hex_f6.hex_08.Thm_GlobalTheory_T_exists_max_valuation_ideal_splitPlace_and_conjugate
import Theorems.hex_09.hex_f7.Thm_GlobalTheory_T_isSchwartzBruhatHalf_iff_pullback_matrix
import Theorems.hex_c9.hex_45.Thm_GlobalTheory_T_schwartzBruhatHalf_span_modulated_translates
import Theorems.hex_5c.hex_02.Thm_GlobalTheory_T_splitPlaceAdjointMatrix_homLattice_bounded_conjugateIdeal
import Theorems.hex_a2.hex_98.Thm_GlobalTheory_T_splitPlaceBoundedMatrix_from_halfHomLattice
import Theorems.hex_09.hex_65.Thm_GlobalTheory_T_splitPlaceHomLattice_entries_bounded_by_idealValuation
import Theorems.hex_55.hex_ec.Thm_GlobalTheory_T_split_weil_phi_inner_product
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_T_theta_inner_product_hermitian
import Theorems.hex_65.hex_28.Thm_GlobalTheory_ThetaClosed_isThetaFunO_heisO_all
import Theorems.hex_37.hex_f8.Thm_GlobalTheory_WeilVacMove_isTheta_add
import Theorems.hex_f7.hex_01.Thm_GlobalTheory_WeilVacMove_isTheta_smul
import Theorems.hex_0e.hex_3b.Thm_GlobalTheory_WeilVacMove_isTheta_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceIsometry
open GlobalTheory.SplitScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
open Classical
theorem ipO_translates (hψ : IsStdChar D ψ (-1)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) {a : AE D}
    (ha : IsSplitIdem D a) {μ : Measure (WO S T)} {𝓕 : Set (WO S T)} (hμ : IsCovolOne (ratL T S) μ 𝓕)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (hl : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) f)
    (hn : nrm2 μ 𝓕 f = 1) {x x' y y' : WO S T} (hx : IsHalf a x) (hx' : IsHalf a x') (hy : IsHalf (cA D a) y)
    (hy' : IsHalf (cA D a) y') :
    ipO μ 𝓕 (heisO ψ S T y (heisO ψ S T x f)) (heisO ψ S T y' (heisO ψ S T x' f)) =
      if x - x' ∈ (latO S T ΛS ΛT fun _ => True) ∧ y - y' ∈ latO S T ΛS ΛT fun _ => True then
        ψ (symplO S T (y - y') x') else 0 := by
  have hb := isSplitIdem_conj ha
  have h0 : cA D a * a = 0 := by rw [mul_comm]; exact ha.2.1
  have h0' : cA D (cA D a) * cA D a = 0 := by rw [mul_comm]; exact hb.2.1
  have th : ∀ w g, IsThetaFunO ψ S T g → IsThetaFunO ψ S T (heisO ψ S T w g) := fun w g hg =>
    GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ hg w
  have I := GlobalTheory.T.theta_inner_product_hermitian D ψ S T μ 𝓕 hψ hμ
  have t1 := th y _ (th x _ hf)
  have t2 := th y' _ (th x' _ hf)
  have key : ∀ l, heisO ψ S T l f = f → ψ (symplO S T l (y - y') + symplO S T l (x - x')) ≠ 1 →
      ipO μ 𝓕 (heisO ψ S T y (heisO ψ S T x f)) (heisO ψ S T y' (heisO ψ S T x' f)) = 0 := fun l h hne => by
    refine eq_zero_of_eq_mul hne ?_
    have e := ((I _ _ t1 t2).2.2.2.2.2.2.1 l).1
    rw [heisO_eigen h, heisO_eigen h, ((I _ _ t1 (GlobalTheory.WeilVacMove.isTheta_smul _ t2)).2.2.1 _).1,
      ((I _ _ t1 t2).2.2.1 _).2, ← mul_assoc, char_mul_conj hψ] at e
    rw [symplO_sub_right, symplO_sub_right, sub_add_sub_comm, e]
  split_ifs with h
  · have e1 : heisO ψ S T x f = heisO ψ S T x' f := by
      rw [← add_sub_cancel x' x, heisO_add_of_orth ψ S T (symplO_eq_zero S T h0 hx' (isHalf_sub hx hx')),
        hl.2 a ha _ h.1 (isHalf_sub hx hx')]
    have e2 : heisO ψ S T y (heisO ψ S T x' f) =
        ψ (symplO S T (y - y') x') • heisO ψ S T y' (heisO ψ S T x' f) := by
      have := heisO_eigen (hl.2 _ hb _ h.2 (isHalf_sub hy hy')) x' y'
      rw [symplO_eq_zero S T h0' (isHalf_sub hy hy') hy', zero_add] at this
      rw [← this, ← heisO_add_of_orth ψ S T (symplO_eq_zero S T h0' (isHalf_sub hy hy') hy'), sub_add_cancel]
    rw [e1, e2, ((I _ _ t2 t2).2.2.1 _).1, ((I _ _ (th x' _ hf) (th x' _ hf)).2.2.2.2.2.2.1 y').1,
      ((I _ _ hf hf).2.2.2.2.2.2.1 x').1, (I _ _ hf hf).2.2.2.2.1, hn, Complex.ofReal_one, mul_one]
  · rcases not_and_or.1 h with h | h
    · obtain ⟨l, hl1, hl2, hl3⟩ := exists_pair_ne_one hψ hS hT ha (isHalf_sub hx hx') h
      refine key l (hl.2 _ hb l hl1 hl2) ?_
      rwa [symplO_eq_zero S T h0' hl2 (isHalf_sub hy hy'), zero_add]
    · obtain ⟨l, hl1, hl2, hl3⟩ := exists_pair_ne_one hψ hS hT hb (isHalf_sub hy hy') h
      rw [GlobalTheory.DualPairCheck.cA_cA] at hl2
      refine key l (hl.2 _ ha l hl1 hl2) ?_
      rwa [symplO_eq_zero S T h0 hl2 (isHalf_sub hx hx'), add_zero]
end GlobalTheory.PlaceIsometry
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PlaceIsometry
open GlobalTheory.SplitScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem placeModel_isometry : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (f₀ : WO S T → ℂ) (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsBase ψ θ S T sS sT ΛS ΛT f₀ → IsCovolOne (ratL T S) μ 𝓕 → ∀ (v : FinPl D) (a : AE D), IsSplitIdem D a → ∀ (m n : ℕ) (κ : WO S T → Matrix (Fin m) (Fin n) (Fv D.host.F v)), IsCoord a (latO S T ΛS ΛT fun _ => True) κ → ∀ Tm, IsPlaceModel ψ (symplO S T) (heisO ψ S T) a (latO S T ΛS ΛT fun _ => True) 1 f₀ Tm → ∀ ν : Measure (Fv D.host.F v), ν.IsAddHaarMeasure → GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n) (κ '' {t | t ∈ (latO S T ΛS ΛT fun _ => True) ∧ IsHalf a t}) ≠ 0 ∧ GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n) (κ '' {t | t ∈ (latO S T ΛS ΛT fun _ => True) ∧ IsHalf a t}) ≠ ⊤ ∧ ∀ Φ₁ ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin m) (Fin n) (Fv D.host.F v)), ∀ Φ₂ ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin m) (Fin n) (Fv D.host.F v)), ((GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n) (κ '' {t | t ∈ (latO S T ΛS ΛT fun _ => True) ∧ IsHalf a t})).toReal : ℂ) * ipO μ 𝓕 (Tm (pull a κ Φ₁)) (Tm (pull a κ Φ₂)) = GlobalTheory.SplitWeil.ip ν Φ₁ Φ₂ := by
  intro D ψ θ S T sS sT ΛS ΛT f₀ μ 𝓕 hB hμ v a ha m n κ hκ Tm hTm ν hν
  have hψ := base_std hB
  have hS := hB.2.2.1
  have hT := hB.2.2.2.1
  letI := GlobalTheory.LocalData.complRel v
  haveI := GlobalTheory.LocalData.isLocalField v
  haveI : BorelSpace (Fv D.host.F v) := ⟨rfl⟩
  haveI := GlobalTheory.SplitWeil.secondCountable (Fv D.host.F v)
  haveI : BorelSpace (Matrix (Fin m) (Fin n) (Fv D.host.F v)) :=
    inferInstanceAs (BorelSpace (Fin m → Fin n → Fv D.host.F v))
  haveI : (GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI : SecondCountableTopology (Matrix (Fin m) (Fin n) (Fv D.host.F v)) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin n → Fv D.host.F v))
  obtain ⟨σ, h1, h2, h3⟩ := exists_section hκ
  have h4 : ∀ t, IsHalf a t → σ (κ t) = t := fun t ht => hκ.2.1.injOn (h1 _) ht (h2 _)
  have hp : ∀ Φ, pull a κ Φ ∘ σ = Φ := fun Φ => funext fun z => by
    simp only [Function.comp, pull, if_pos (h1 z), h2]
  refine ⟨(hκ.2.2.1.measure_pos _ ⟨κ 0, 0, ⟨zero_mem _, fun _ _ => mul_zero _⟩, rfl⟩).ne',
    hκ.2.2.2.measure_lt_top.ne, ?_⟩
  obtain ⟨w1, w2⟩ := GlobalTheory.T.schwartzBruhatHalf_span_modulated_translates D ψ S T ΛS ΛT hψ hS hT a ha.1 ha.2.1 (infPart_splitIdem ha)
  obtain ⟨c1, c2⟩ := GlobalTheory.T.isSchwartzBruhatHalf_iff_pullback_matrix D S T v m n a _ κ hκ
  have I := GlobalTheory.T.theta_inner_product_hermitian D ψ S T μ 𝓕 hψ hμ
  set W := {Ψ : WO S T → ℂ | ∃ x y : WO S T, IsHalf a x ∧ IsHalf (cA D a) y ∧
    Ψ = fun t => ψ (symplO S T t y) * halfInd a (latO S T ΛS ΛT fun _ => True) (t + x)} with hW
  have good : ∀ Ψ ∈ Submodule.span ℂ W, IsThetaFunO ψ S T (Tm Ψ) ∧
      Ψ ∘ σ ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin m) (Fin n) (Fv D.host.F v)) := fun Ψ h => by
    induction h using Submodule.span_induction with
    | mem Ψ h =>
      obtain ⟨x, y, hx, hy, rfl⟩ := h
      obtain ⟨Φ, hΦ, e⟩ := c2 _ (w1 x y hx hy).1
      refine ⟨?_, by rw [e, hp]; exact hΦ⟩
      rw [(w1 x y hx hy).2 f₀ Tm hTm]
      exact GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ
        (GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ (base_theta hB) x) y
    | zero => exact ⟨by rw [map_zero]; exact GlobalTheory.WeilVacMove.isTheta_zero, zero_mem _⟩
    | add _ _ _ _ p q => exact ⟨by rw [map_add]; exact GlobalTheory.WeilVacMove.isTheta_add p.1 q.1, add_mem p.2 q.2⟩
    | smul c _ _ p =>
      exact ⟨by rw [map_smul]; exact GlobalTheory.WeilVacMove.isTheta_smul c p.1, Submodule.smul_mem _ c p.2⟩
  have int : ∀ Ψ ∈ Submodule.span ℂ W, ∀ Ψ' ∈ Submodule.span ℂ W,
      Integrable (fun z => Ψ (σ z) * (starRingEnd ℂ) (Ψ' (σ z))) (GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n)) :=
    fun Ψ h Ψ' h' => Continuous.integrable_of_hasCompactSupport
      ((good Ψ h).2.1.continuous.mul (Complex.continuous_conj.comp (good Ψ' h').2.1.continuous))
      (HasCompactSupport.mul_right (good Ψ h).2.2)
  have main : ∀ Ψ ∈ Submodule.span ℂ W, ∀ Ψ' ∈ Submodule.span ℂ W,
      ((GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n)
        (κ '' {t | t ∈ (latO S T ΛS ΛT fun _ => True) ∧ IsHalf a t})).toReal : ℂ) * ipO μ 𝓕 (Tm Ψ) (Tm Ψ') =
      ∫ z, Ψ (σ z) * (starRingEnd ℂ) (Ψ' (σ z)) ∂(GlobalTheory.SplitWeil.volM ν (Fin m) (Fin n)) := fun Ψ h Ψ' h' => by
    induction h, h' using Submodule.span_induction₂ with
    | mem_mem Ψ Ψ' h h' =>
      obtain ⟨x, y, hx, hy, rfl⟩ := h
      obtain ⟨x', y', hx', hy', rfl⟩ := h'
      rw [(w1 x y hx hy).2 f₀ Tm hTm, (w1 x' y' hx' hy').2 f₀ Tm hTm,
        ipO_translates hψ hS hT ha hμ (base_theta hB) hB.2.2.2.2.2.lat (restrictedTensorBasePoint_norm_sq hB hμ) hx hx' hy hy']
      exact (integral_waves hψ hS hT ha _ h1 h2 h3 h4 hκ.2.2.1.measurableSet hx hx' hy hy').symm
    | zero_left => simp [ipO]
    | zero_right => simp [ipO]
    | add_left x y z hx hy hz p q =>
      rw [map_add, ((I _ _ (good x hx).1 (good z hz).1).2.2.2.1 _ (good y hy).1).1, mul_add, p, q,
        ← integral_add (int x hx z hz) (int y hy z hz)]
      simp only [Pi.add_apply, add_mul]
    | add_right x y z hx hy hz p q =>
      rw [map_add, ((I _ _ (good y hy).1 (good x hx).1).2.2.2.1 _ (good z hz).1).2, mul_add, p, q,
        ← integral_add (int x hx y hy) (int x hx z hz)]
      simp only [Pi.add_apply, map_add, mul_add]
    | smul_left c x y hx hy p =>
      rw [map_smul, ((I _ _ (good x hx).1 (good y hy).1).2.2.1 c).1, mul_left_comm, p, ← integral_const_mul]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    | smul_right c x y hx hy p =>
      rw [map_smul, ((I _ _ (good x hx).1 (good y hy).1).2.2.1 c).2, mul_left_comm, p, ← integral_const_mul]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm]
  intro Φ₁ p Φ₂ q
  rw [main _ (w2 _ (c1 _ p)) _ (w2 _ (c1 _ q))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact congrArg₂ (fun s t => s * (starRingEnd ℂ) t) (congrFun (hp Φ₁) z) (congrFun (hp Φ₂) z)
end GlobalTheory.PlaceIsometry
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitLatticeHalves
theorem splitLattice : ∀ D : D7, SplitLattice D := by
  intro D S T ΛS ΛT βS βT hS hT hfS hfT v φ e he
  obtain ⟨⟨a, haA, ha0, hmax⟩, ⟨b, hbA, hb0, hbmax⟩⟩ := GlobalTheory.T.exists_max_valuation_ideal_splitPlace_and_conjugate D v φ e he
  refine ⟨⟨a, haA, ha0, hmax, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩,
    ⟨b, hbA, hb0, hbmax, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩⟩
  · rintro ⟨t, ⟨ht, -⟩, rfl⟩
    exact GlobalTheory.T.splitPlaceHomLattice_entries_bounded_by_idealValuation D S T ΛS ΛT βS βT hS hT hfS hfT v φ e he a hmax t ht
  · obtain ⟨u, hu, hh, rfl⟩ := GlobalTheory.T.splitPlaceBoundedMatrix_from_halfHomLattice D S T ΛS ΛT βS βT hS hT hfS hfT v φ e he a haA ha0 y hy
    exact ⟨u, ⟨hu, hh⟩, rfl⟩
  · rintro ⟨t, ⟨ht, -⟩, rfl⟩
    exact GlobalTheory.T.splitPlaceAdjointMatrix_homLattice_bounded_conjugateIdeal D S T ΛS ΛT βS βT hS hT hfS hfT v φ e he b hbmax t ht
  · obtain ⟨u, hu, hh, rfl⟩ := GlobalTheory.T.conjugatePlaceBoundedMatrix_from_conjugateHalfHomLattice D S T ΛS ΛT βS βT hS hT hfS hfT v φ e he b hbA hb0 y hy
    exact ⟨u, ⟨hu, hh⟩, rfl⟩
end GlobalTheory.SplitLatticeHalves
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.LiftRows (Given)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl IsBase onHalf phiQ rdQ)
noncomputable section
namespace GlobalTheory.ThetaNormTwist
theorem normSq_thetaLocalDatum_at_twistPlace_alt : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)) (f₀ : WO S T → ℂ) (m : Measure (WO S T)) (X : Set (WO S T)), IsBase ψ θ S T sS sT ΛS ΛT f₀ → IsCovolOne (ratL T S) m X → Formalism.L2.DIV.IsFrame βS ΛS → Formalism.L2.DIV.IsFrame βT ΛT → ∀ (PP : Pl D.host.E) (v : FinPl D) (φ : SplitProj D v) (e : AE D), IsIdemOf φ e → IsProjAt φ PP → ((∃ a : D.host.E, a ∈ D.host.AA ∧ Valued.v (rdQ φ a) = 1) ∧ ∀ a : D.host.E, a ∈ D.host.AA → Valued.v (rdQ φ a) ≤ 1) → ∀ r : ℕ, r ≤ S.rank → r ≤ T.rank → ∀ (ξ : (kP PP)ˣ →* ℂˣ) (mu : (Fv D.host.F v)ˣ →* ℂˣ), LiftsChar φ PP mu ξ → ∀ x, IsThetaAt ψ (symplO S T) (heisO ψ S T) e (latO S T ΛS ΛT fun _ => True) 1 f₀ (onHalf φ S T (frCo φ βS) (frCo φ βT) e (phiQ v r mu)) x → nrm2 m X x = zinv PP 0 r * ((Ideal.absNorm PP.asIdeal : ℝ) ^ (r * (T.rank - r)))⁻¹ := by
  intro D ψ θ S T sS sT ΛS ΛT βS βT f₀ m X hB hcov hfS hfT PP v φ e he hP hA r hrS hrT ξ mu hmu x hx
  haveI : BorelSpace (Fv D.host.F v) := ⟨rfl⟩
  obtain ⟨⟨Tm, hTm⟩, hxall⟩ := hx
  have hxT := hxall Tm hTm
  have hco := (GlobalTheory.PlaceCoord.isCoord_mapCo D S T ΛS ΛT hB.2.2.1 hB.2.2.2.1 v φ e he (frCo φ βS) (frCo φ βT)).1
  let ν : Measure (Fv D.host.F v) := Measure.addHaar
  have hν : ν.IsAddHaarMeasure := inferInstance
  obtain ⟨hv0, hvT, hiso⟩ := GlobalTheory.PlaceIsometry.placeModel_isometry D ψ θ S T sS sT ΛS ΛT f₀ m X hB hcov v e he.1
    T.rank S.rank (GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.mapCo φ S T (frCo φ βS) (frCo φ βT)) hco Tm hTm ν hν
  obtain ⟨hip, hSB⟩ := GlobalTheory.T.split_weil_phi_inner_product D PP v φ hP S.rank T.rank r hrS hrT ξ mu hmu ν hν

  obtain ⟨⟨a0, ha0, -, hmax, himg⟩, -⟩ :=
    GlobalTheory.SplitLatticeHalves.splitLattice D S T ΛS ΛT βS βT hB.2.2.1 hB.2.2.2.1 hfS hfT v φ e he
  have hval : Valued.v (rdQ φ a0) = 1 := by
    obtain ⟨⟨a1, ha1, h1⟩, hle⟩ := hA
    exact le_antisymm (hle a0 ha0) (h1 ▸ hmax a1 ha1)
  rw [hval] at himg
  have key := hiso _ hSB _ hSB
  rw [himg, hip] at key
  rw [← GlobalTheory.PlaceTensor.onHalf_eq_pull] at key
  rw [← hxT] at key
  have hne : ((GlobalTheory.SplitWeil.volM ν (Fin T.rank) (Fin S.rank) {y | ∀ i j, Valued.v (y i j) ≤ 1}).toReal : ℂ) ≠ 0 := by
    rw [← himg]
    exact_mod_cast ENNReal.toReal_ne_zero.mpr ⟨hv0, hvT⟩
  have e2 : GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.ipO m X x x = ((nrm2 m X x : ℝ) : ℂ) := by
    unfold GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.ipO nrm2
    rw [← integral_complex_ofReal]
    congr 1
    funext w
    rw [Complex.mul_conj']
    push_cast
    ring
  rw [e2] at key
  push_cast at key
  have key2 := mul_left_cancel₀ hne key
  apply Complex.ofReal_injective
  rw [key2]
  push_cast
  ring
end GlobalTheory.ThetaNormTwist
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (SplitProj IsProjAt IsIdemOf LiftsChar rdA grpCo frCo gAt)
open GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection (Blocks parahoric datum)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.LiftRows (Given)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl IsBase onHalf phiQ rdQ)
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D)) (f₀ : WO S T → ℂ) (m : Measure (WO S T)) (X : Set (WO S T)), IsBase ψ θ S T sS sT ΛS ΛT f₀ → IsCovolOne (ratL T S) m X → Formalism.L2.DIV.IsFrame βS ΛS → Formalism.L2.DIV.IsFrame βT ΛT → ∀ (PP : Pl D.host.E) (v : FinPl D) (φ : SplitProj D v) (e : AE D), IsIdemOf φ e → IsProjAt φ PP → ((∃ a : D.host.E, a ∈ D.host.AA ∧ Valued.v (rdQ φ a) = 1) ∧ ∀ a : D.host.E, a ∈ D.host.AA → Valued.v (rdQ φ a) ≤ 1) → ∀ r : ℕ, r ≤ S.rank → r ≤ T.rank → ∀ (ξ : (kP PP)ˣ →* ℂˣ) (mu : (Fv D.host.F v)ˣ →* ℂˣ), LiftsChar φ PP mu ξ → ∀ x, IsThetaAt ψ (symplO S T) (heisO ψ S T) e (latO S T ΛS ΛT fun _ => True) 1 f₀ (onHalf φ S T (frCo φ βS) (frCo φ βT) e (phiQ v r mu)) x → nrm2 m X x = zinv PP 0 r * ((Ideal.absNorm PP.asIdeal : ℝ) ^ (r * (T.rank - r)))⁻¹ := by
  first | exact @GlobalTheory.ThetaNormTwist.normSq_thetaLocalDatum_at_twistPlace_alt | exact GlobalTheory.ThetaNormTwist.normSq_thetaLocalDatum_at_twistPlace_alt | (intros; apply GlobalTheory.ThetaNormTwist.normSq_thetaLocalDatum_at_twistPlace_alt <;> assumption)
