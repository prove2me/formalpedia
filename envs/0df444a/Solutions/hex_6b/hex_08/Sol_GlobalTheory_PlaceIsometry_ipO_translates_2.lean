-- Prove2me | solution 2 for GlobalTheory.PlaceIsometry.ipO_translates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:17.800333+00:00
-- url     : https://prove2.me/submissions/530b8bf7-f2ef-41ee-ae9c-454b91efac16

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_5f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSchwartzBruhatHalfIffPullbackMatrixStatement
import Definitions.hex_38.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatHalfSpanModulatedTranslatesStatement
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerModelIsometryHalfLatticeVolumeOne
import Theorems.hex_80.hex_ca.Thm_GlobalTheory_PlaceIsometry_eq_zero_of_eq_mul
import Theorems.hex_e1.hex_ef.Thm_GlobalTheory_PlaceIsometry_isHalf_sub
import Theorems.hex_27.hex_3b.Thm_GlobalTheory_PlaceIsometry_char_mul_conj
import Theorems.hex_02.hex_44.Thm_GlobalTheory_PlaceIsometry_symplO_sub_right
import Theorems.hex_50.hex_4e.Thm_GlobalTheory_PlaceIsometry_exists_pair_ne_one
import Theorems.hex_4d.hex_e4.Thm_GlobalTheory_PlaceIsometry_heisO_eigen
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_HalfCoordSB_isHalf_sub
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_27.hex_14.Thm_GlobalTheory_SplitScalar_heisO_add_of_orth
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_57.hex_e7.Thm_GlobalTheory_SplitScalar_symplO_eq_zero
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_T_theta_inner_product_hermitian
import Theorems.hex_65.hex_28.Thm_GlobalTheory_ThetaClosed_isThetaFunO_heisO_all
import Theorems.hex_f7.hex_01.Thm_GlobalTheory_WeilVacMove_isTheta_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceIsometry
open GlobalTheory.SplitScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
open Classical
namespace GlobalTheory.PlaceIsometry
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) {a : AE D}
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
