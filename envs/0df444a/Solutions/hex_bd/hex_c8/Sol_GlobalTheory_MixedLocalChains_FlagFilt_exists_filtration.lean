-- Prove2me | solution 1 for GlobalTheory.MixedLocalChains.FlagFilt.exists_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:47:14.492786+00:00
-- url     : https://prove2.me/submissions/e5830164-ed11-4284-9f89-7474bd1441e4

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Definitions.hex_f3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationFlagFiltrationExists
import Theorems.hex_82.hex_eb.Thm_GlobalTheory_MixedLocalChains_FlagFilt_kills_of_mono
import Theorems.hex_8c.hex_5c.Thm_GlobalTheory_MixedLocalChains_FlagFilt_kills_of_isExt
import Theorems.hex_9d.hex_a4.Thm_GlobalTheory_MixedLocalChains_FlagFilt_isZero_stepPres_zero
import Theorems.hex_b3.hex_e8.Thm_GlobalTheory_MixedLocalChains_FlagFilt_isExt_step
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.MixedLocalChains GlobalTheory.MixedLocalChains.FlagFilt
namespace GlobalTheory.MixedLocalChains.FlagFilt
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O),
    GlobalTheory.IsNormalScheme B.X → ∀ (P : Pres B) (g : Γ(B.X, ⊤)), Kills g P.mod →
    (haveI := P.iso; Nonempty (GlobalTheory.Vert.Model.FlagPair (GlobalTheory.Vert.Model.GenIso.ofHom P.ψ) P.r)) →
    ∃ (Qs : Fin (P.r + 1) → Pres B) (Rs : Fin P.r → Pres B), IsZero (Qs 0).mod ∧
      Nonempty ((Qs (Fin.last P.r)).mod ≅ P.mod) ∧ (∀ i, (Rs i).r = 1) ∧
      (∀ i, Kills g (Qs i).mod) ∧ (∀ i, Kills g (Rs i).mod) ∧
      ∀ i : Fin P.r, IsExt (Qs i.castSucc).mod (Qs i.succ).mod (Rs i).mod := by
  intro O _ _ _ p _ _ _ B _ P g hg hFP
  haveI := P.iso
  obtain ⟨FP⟩ := hFP
  have hK : ∀ i, Kills g (stepPres FP i).mod := fun i =>
    Fin.reverseInduction (motive := fun i => Kills g (stepPres FP i).mod)
      (kills_of_mono (stepPresLastIso FP).hom hg)
      (fun j h => (kills_of_isExt (isExt_step FP j) h).1) i
  exact ⟨stepPres FP, grPres FP, isZero_stepPres_zero FP, ⟨stepPresLastIso FP⟩, fun _ => rfl, hK,
    fun i => (kills_of_isExt (isExt_step FP i) (hK i.succ)).2, isExt_step FP⟩
end GlobalTheory.MixedLocalChains.FlagFilt
