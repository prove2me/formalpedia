-- Prove2me | solution 2 for GlobalTheory.GlueUnique.glued_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:47.465518+00:00
-- url     : https://prove2.me/submissions/ee2fce1a-0ec0-455f-97c0-0a6c2d02cae7

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_8d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedHermitianLatticeUnique
import Theorems.hex_ba.hex_be.Thm_GlobalTheory_GlueUnique_mem_of_inc_mem_hat
import Theorems.hex_a7.hex_c4.Thm_GlobalTheory_GlueUnique_inCmp_iff
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_cf.hex_7d.Thm_GlobalTheory_AdIsom_idem_mem
import Theorems.hex_93.hex_15.Thm_GlobalTheory_AdIsom_idem_mul_self
import Theorems.hex_9a.hex_77.Thm_GlobalTheory_AdIsom_mem_hat_of_idem
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_AdIsom_smul_mem_hat
import Theorems.hex_e9.hex_ec.Thm_GlobalTheory_AdIsom_vA_mem_hat
import Theorems.hex_82.hex_0f.Thm_GlobalTheory_Member_PrincLevel_smul_mem_hat
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_PrincInLevel_smul_mem_hat
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory GlobalTheory.GlueUnique
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.GlueUnique
theorem _root_.solution {u : D.what₂.Word} {π : 𝓞 D.host.E} (hπ : IsPi u π) {Y X : HSp D} {ι : X.V →ₗ[D.host.E] Y.V}
    {z : Y.V} {L₀ : Lat X} {f₀ : Pl D.host.E → Fin X.rank → EAf D} {L L' : Submodule (𝓞 D.host.E) Y.V}
    (h : IsGlued Y X ι z u π L₀ f₀ L) (h' : IsGlued Y X ι z u π L₀ f₀ L') : L ≤ L' := by
  intro x hx
  have hfg : (Formalism.L2.Herm.crdLat Y L').FG := h'.1.map _
  have h1 : vA Y x ∈ hat (Formalism.L2.Herm.crdLat Y L') := mem_hat_of_idem hfg fun w =>
    ((inCmp_iff hπ h h' w _).1 ⟨smul_mem_hat (idem_mem w) (vA_mem_hat Y hx), by rw [smul_smul, idem_mul_self]⟩).1
  obtain ⟨x', hx', e⟩ := mem_of_inc_mem_hat hfg h1
  rwa [← (Formalism.L2.Herm.crd Y).injective e]
end GlobalTheory.GlueUnique
