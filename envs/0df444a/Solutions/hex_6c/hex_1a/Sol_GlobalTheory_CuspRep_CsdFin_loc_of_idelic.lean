-- Prove2me | solution 1 for GlobalTheory.CuspRep.CsdFin.loc_of_idelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:08:59.496703+00:00
-- url     : https://prove2.me/submissions/e233a2e0-6a87-4102-b1f3-1e20a236fa11

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_4b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharConjSelfDualFiniteIdelicIffLocal
import Theorems.hex_b9.hex_8f.Thm_GlobalTheory_CuspRep_NormTriv_conjFin_finSingle
import Theorems.hex_b1.hex_fe.Thm_GlobalTheory_CuspRep_NormTriv_finId_finSingle
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.FrobDense GlobalTheory.CuspRep.NormTriv
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CsdFin
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation "𝐜" => AlgEquiv.toRingEquiv (IsCMField.complexConj L)
namespace GlobalTheory.CuspRep.CsdFin
theorem _root_.solution (χ : HChar L)
    (h : ∀ u : (Af L)ˣ, χ.1 (finId L (Units.map (conjFin 𝐜).toMonoidHom u)⁻¹) = χ.1 (finId L u))
    {w w' : HeightOneSpectrum (𝓞 L)} (hc : GlobalTheory.Mem.Chr.ConjPl 𝐜 w w') (k : Lˣ) :
    χ.locK w' (cU 𝐜 k) = (χ.locK w k)⁻¹ := by
  have h1 := h (Units.map (Neutral.B1.finiteSingle L w) (atFin w k))
  rw [conjFin_finSingle 𝐜 hc, map_inv, finId_finSingle, finId_finSingle, map_inv] at h1
  change χ.1 (localIdele L w' (atFin w' (cU 𝐜 k))) = (χ.1 (localIdele L w (atFin w k)))⁻¹
  rw [← h1, inv_inv]
end GlobalTheory.CuspRep.CsdFin
