-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_Act_rowLat_map__f0bb2d4556cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:28.710012+00:00
-- url     : https://prove2.me/submissions/db595474-6e4c-4bb6-83ee-a68407be7cad

import Mathlib
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Theorems.hex_3c.hex_0d.Thm_Formalism_L2_SG_Pf_IsFixedConv_mapL
import Theorems.hex_3e.hex_96.Thm_Formalism_L2_SG_Pf_IsLift_mapL
import Theorems.hex_15.hex_6f.Thm_Formalism_L2_SG_Pf_XLam_mapL
import Theorems.hex_5a.hex_2a.Thm_Formalism_L2_SG_Pf_XS_mapFlag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution (hLI : ∀ (β : (VS D).V ≃ₗ[D.host.E] (VS D).V), β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT →
      ∀ Λ : Submodule (𝓞 D.host.E) (VS D).V,
        (Λ ∈ Formalism.HermitianLatticesTheory.genus (VS D).hT (VS D).L0 → Formalism.HermitianLatticesTheory.gmap β Λ ∈ Formalism.HermitianLatticesTheory.genus (VS D).hT (VS D).L0) ∧
        (Submodule.IsLattice D.host.E Λ → Submodule.IsLattice D.host.E (Formalism.HermitianLatticesTheory.gmap β Λ)) ∧
        (Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ → Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT (Formalism.HermitianLatticesTheory.gmap β Λ)))
    {T : D.host.E} (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hβ : β ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (F0 : FlagG (VS D) D.R.rS T) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (h : IsRowLat D F0 Λ) : IsRowLat D (Formalism.L2.SG.Saturated.mapFlag β hβ F0) (Formalism.HermitianLatticesTheory.gmap β Λ) := by
  obtain ⟨hg, ⟨hlat, hun, hlift, hconv⟩, hX⟩ := h
  have hb := hLI β hβ Λ
  refine ⟨hb.1 hg, ⟨hb.2.1 hlat, hb.2.2 hun, (Formalism.L2.SG.Pf.IsLift_mapL β hβ Λ (lf D F0)).2 hlift,
    (Formalism.L2.SG.Pf.IsFixedConv_mapL β hβ (gS D) Λ (lf D F0)).2 hconv⟩, ?_⟩
  rw [show lf D (Formalism.L2.SG.Saturated.mapFlag β hβ F0) = mapL β hβ (lf D F0) from rfl, Formalism.L2.SG.Pf.XLam_mapL β hβ,
    Formalism.L2.SG.Pf.XS_mapFlag D β hβ, hX]
end Formalism.L2.SG.Pf.Act
