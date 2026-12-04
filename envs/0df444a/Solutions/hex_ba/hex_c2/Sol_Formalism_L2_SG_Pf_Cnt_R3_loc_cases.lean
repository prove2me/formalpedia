-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.loc_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:52:26.124513+00:00
-- url     : https://prove2.me/submissions/331df080-9653-4e03-a7d9-1d2425c56083

import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_34.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CoeffOfSpan
import Theorems.hex_0b.hex_a0.Thm_Formalism_L2_SG_Pf_Cnt_R3_loc_BB_g
import Theorems.hex_0b.hex_9b.Thm_Formalism_L2_SG_Pf_Cnt_R3_loc_BB_ng
import Theorems.hex_97.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {F' : LFlag (VS D) D.R.rS T'}
variable (hw : LinearIndependent D.host.E (Sum.elim F0.fvec F'.fl.fvec))
include hw
variable {Λ : Submodule (𝓞 D.host.E) (VS D).V}
  (hB : Λ ⊓ (UPair D F0 F').restrictScalars (𝓞 D.host.E) = BB D F0 F')
include hB
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution {v : (VS D).V} (hv : v ∈ BB D F0 F') (P : HeightOneSpectrum (𝓞 D.host.E)) :
    ((((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal) → ∃ s : 𝓞 D.host.E, s ∉ P.asIdeal ∧ s • v ∈ MMg D F0 F') ∧
    ((((gS D : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal) → ∃ s : 𝓞 D.host.E, s ∉ P.asIdeal ∧ s • v ∈ UUS D F0 F') := by
  have := P.isPrime
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · have h1 : v ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (MMg D F0 F') := by
      rw [← loc_BB_g D F0 F' P.asIdeal hg]; exact Formalism.L2.SG.Pf.le_locP' _ _ hv
    obtain ⟨s, hs, hsv⟩ := h1
    exact ⟨s, hs, hsv⟩
  · have h1 : v ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (UUS D F0 F') := by
      rw [← loc_BB_ng D F0 F' P.asIdeal hg]; exact Formalism.L2.SG.Pf.le_locP' _ _ hv
    obtain ⟨s, hs, hsv⟩ := h1
    exact ⟨s, hs, hsv⟩
end Formalism.L2.SG.Pf.Cnt.R3
