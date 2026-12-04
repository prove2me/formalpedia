-- Prove2me | solution 1 for GlobalTheory.SplitHecke.chi_detU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:11.716565+00:00
-- url     : https://prove2.me/submissions/7923809a-49ae-483a-b4de-8d8a27303f4a

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolutionStatement
import Definitions.hex_ea.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotentStatement
import Definitions.hex_96.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCardStatement
import Definitions.hex_9e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletionStatement
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChartStatement
import Definitions.hex_6d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplitStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponentStatement
import Definitions.hex_06.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeElementComponentMemStandardDoubleCosetStatement
import Definitions.hex_e4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankReductionRangeAddCorankStatement
import Definitions.hex_e1.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardCosetsEqSubspacesKernelResidueStatement
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCardMatricesMulEqZeroStatement
import Definitions.hex_b1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardSubspacesKerTransposeEqCardRangeStatement
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Theorems.hex_da.hex_13.Thm_GlobalTheory_SplitHecke_one_sub_mul_idem
import Theorems.hex_7e.hex_18.Thm_GlobalTheory_SplitHecke_Chart_map_e
import Theorems.hex_1c.hex_9c.Thm_GlobalTheory_SplitHecke_chi_of_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_SplitHecke_rho_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum Formalism.IndefR.Mult IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHecke
open IsLocalRing GlobalTheory.SplitScalar GlobalTheory.AdelicLatMove
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v}
namespace GlobalTheory.SplitHecke
theorem _root_.solution (he : e * e = e) (hπ : Chart e v π) {V : HSp D} (β : GL (Fin V.rank) (Fv D.host.F v))
    {p : Ov D v} {x : (AE D)ˣ} (hx1 : (1 - e) * (x : AE D) = 1 - e)
    (hx2 : π x = algebraMap (Ov D v) (Fv D.host.F v) p) {χ : (AE D)ˣ →* Circle}
    (hχ : ∀ y : (AE D)ˣ, (1 - e) * (y : AE D) = 1 - e → finPart D (e * (y : AE D)) ∈ intAE D →
      finPart D (e * ((y⁻¹ : (AE D)ˣ) : AE D)) ∈ intAE D → χ y = 1)
    {g : GA D V} {j : ℕ} {u : (Ov D v)ˣ}
    (hu : (rho V π β g).1.det = algebraMap (Ov D v) (Fv D.host.F v) (p ^ j * u)) :
    χ (detU he V g) = χ x ^ j := by
  have h1 : π (detU he V g : AE D) = π (x ^ j : (AE D)ˣ) * algebraMap (Ov D v) (Fv D.host.F v) u := by
    rw [rho_val, Matrix.det_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul] at hu
    change π (e * (mt V g).det + (1 - e)) = _
    rw [π.map_add, π.map_mul, π.map_sub, π.map_one, hπ.map_e he, one_mul, sub_self, add_zero, RingHom.map_det,
      Units.val_pow_eq_pow_val, π.map_pow, hx2, ← RingHom.map_pow, ← RingHom.map_mul, ← hu]
    rfl
  have h2 : ∀ j : ℕ, (1 - e) * ((x ^ j : (AE D)ˣ) : AE D) = 1 - e := fun j => by
    induction j with
    | zero => rw [pow_zero, Units.val_one, mul_one]
    | succ j ih => rw [pow_succ, Units.val_mul, ← mul_assoc, ih, hx1]
  have h3 : (1 - e) * (e * (mt V g).det + (1 - e)) = 1 - e := one_sub_mul_idem he _
  exact (chi_of_unit (x := x ^ j) (d := detU he V g) hπ (h2 j) h3 hχ h1).trans (χ.map_pow x j)
end GlobalTheory.SplitHecke
