-- Prove2me | solution 1 for UpperTheory.GalS.nc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:02:52.367838+00:00
-- url     : https://prove2.me/submissions/54f103bd-ab30-4573-bd5b-7d4b160d670f

import Definitions.hex_43.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConj
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_d1.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_CuspAOfAb
import Definitions.hex_53.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenPeriodOfLocalGlobal
import Definitions.hex_b4.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolOfUnr
import Theorems.hex_1a.hex_aa.Thm_GlobalTheory_TameEig_wild_mem_Ine
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_8b.hex_c4.Thm_UpperTheory_GalN_Aw_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N
open GlobalTheory GlobalTheory.WeilDeligne
open UpperTheory UpperTheory.GalS
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace UpperTheory.GalS
theorem _root_.solution (T : GlobalTheory.RowTie.WDTie N A) {w : PlE H} (y : A.LP w) : Nc N A y ↔ NcW (T.e w y) := by
  refine and_congr ⟨fun k σ hσ => ?_, fun k σ hσ hw => ?_⟩ (and_congr (T.mono0 w y)
    ⟨fun k γ hγ hc z hz => ?_, fun k γ hγ z hz => ?_⟩)
  · have hI := GlobalTheory.TameEig.wild_mem_Ine (E := H.E) _ σ hσ
    rw [← T.inePol w y σ hI, T.dim]
    exact k σ hI hσ
  · rw [T.inePol w y σ hσ, ← T.dim]
    exact k σ hw
  · exact k γ ⟨hγ, hc⟩ z (by rwa [T.inePol w y γ hγ, ← T.dim])
  · exact k γ hγ.1 hγ.2 z (by rwa [← T.inePol w y γ hγ.1, T.dim])
end UpperTheory.GalS
