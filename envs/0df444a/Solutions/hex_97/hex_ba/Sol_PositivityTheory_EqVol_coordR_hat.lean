-- Prove2me | solution 1 for PositivityTheory.EqVol.coordR_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:43:57.481134+00:00
-- url     : https://prove2.me/submissions/67a712f5-a09c-4840-978b-0d6c7a904326

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
import Theorems.hex_ee.hex_ca.Thm_PositivityTheory_EqVol_coordR_add
import Theorems.hex_9b.hex_98.Thm_PositivityTheory_EqVol_coordR_zero
import Theorems.hex_ea.hex_4a.Thm_PositivityTheory_EqVol_coordR_neg
import Theorems.hex_68.hex_20.Thm_PositivityTheory_EqVol_coordR_tmul
import Theorems.hex_63.hex_73.Thm_GroundTheory_Global_algebraMap_integers_mem_integralFiniteAdeles
import Theorems.hex_f8.hex_e1.Thm_GroundTheory_Global_mem_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
namespace PositivityTheory.EqVol
theorem _root_.solution {Λ : Submodule (𝓞 E) (Fin N → E)} {l : (Fin N → E) →ₗ[F] F} (hl : ∀ x ∈ Λ, ∃ o : 𝓞 F, l x = o)
    {z : Fin N → Adf F E} (hz : z ∈ hatLat F Λ.toAddSubgroup) :
    coordR l _ z ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 F) F := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, x, hx, rfl⟩ := hz
    rw [coordR_tmul]
    obtain ⟨o, ho⟩ := hl x hx
    rw [ho, Algebra.smul_def]
    exact Subring.mul_mem _ (GroundTheory.Global.algebraMap_integers_mem_integralFiniteAdeles F o)
      (GroundTheory.Global.mem_integralFiniteAdeles.2 ha)
  | zero =>
    rw [coordR_zero]
    exact Subring.zero_mem _
  | add u v _ _ hu hv =>
    rw [coordR_add]
    exact Subring.add_mem _ hu hv
  | neg u _ hu =>
    rw [coordR_neg]
    exact Subring.neg_mem _ hu
end PositivityTheory.EqVol
