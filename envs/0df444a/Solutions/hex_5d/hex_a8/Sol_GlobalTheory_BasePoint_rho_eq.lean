-- Prove2me | solution 1 for GlobalTheory.BasePoint.rho_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:13:01.933979+00:00
-- url     : https://prove2.me/submissions/881866c4-0e39-4d14-93fd-686dcf3a5ae2

import Mathlib
import Definitions.hex_4d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPlaceDatumOverNumberField
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Theorems.hex_95.hex_05.Thm_GlobalTheory_BasePoint_rho_apply
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a1.hex_44.Thm_GlobalTheory_AdjDatumNe_idemSum_res
import Theorems.hex_d7.hex_e6.Thm_GlobalTheory_LevelDatum_rowPairing_smul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.BasePoint
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.LevelDatum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (W : HSp D) (β : GL (Fin W.rank) (EAf D)) (e : AE D) {La : Type} [AddCommGroup La] [Module (𝓞 D.host.E) La]
    (ι : La →ₗ[𝓞 D.host.E] (Fin W.rank → D.host.E))
    (hi : ∀ x a, rowP W β e (ι x) a ∈ Formalism.L2.Herm.intAf D.host.F D.host.E)
namespace GlobalTheory.BasePoint
theorem _root_.solution {P : Finset (Pl D.host.E)} (he : IsIdemSum e P) (PP : Pl D.host.E) (hPP : PP ∈ P) (a : Fin W.rank) (x : La)
    (c : 𝓞 D.host.E) (y : Fin W.rank → D.host.E) (hy : pr W β y a ∈ Formalism.L2.Herm.intAf D.host.F D.host.E)
    (h : ι x = D.sp.cm.sig (c : D.host.E) • y) :
    rho W β e ι hi PP a x = Ideal.Quotient.mk _ c * resS D.host.F PP ⟨_, hy⟩ := by
  obtain ⟨h1, h2⟩ := GlobalTheory.AdjDatumNe.idemSum_res he
  have : (⟨_, hi x a⟩ : Formalism.L2.Herm.intAf D.host.F D.host.E) = oToS D.host.F D.host.E c * (⟨_, h1⟩ * ⟨_, hy⟩) := by
    refine Subtype.ext ?_
    change rowP W β e (ι x) a = eToEAf D (c : D.host.E) * rowP W β e y a
    rw [h, rowPairing_smul]
    congr 2
    exact star_star _
  rw [rho_apply, this, map_mul, map_mul, resS_oToS, h2 PP hPP, one_mul]
end GlobalTheory.BasePoint
