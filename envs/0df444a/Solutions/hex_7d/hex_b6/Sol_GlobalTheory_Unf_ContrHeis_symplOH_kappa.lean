-- Prove2me | solution 1 for GlobalTheory.Unf.ContrHeis.symplOH_kappa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:46:52.7866+00:00
-- url     : https://prove2.me/submissions/0786e29b-5aa8-4472-a0ca-59124132aaf4

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_7d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousKappa
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_0e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineLinkGramSimilitudeBijective
import Definitions.hex_b9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLineContractionHeisenbergInvariant
import Theorems.hex_7e.hex_f6.Thm_GlobalTheory_LinkKappa_kappa_props
import Theorems.hex_f0.hex_5f.Thm_GlobalTheory_Unf_LinkGram_link_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.ContrHeis
variable {D : D7}
namespace GlobalTheory.Unf.ContrHeis
theorem _root_.solution {ρ σ : ℕ} {B : BesLev D ρ} {B' : BesLev D σ} (l : Link B B'.L B'.ζ) (S : HSp D)
    (w w' : WO S B'.L) : symplOH B.L S (l.κ S w) (l.κ S w') = -symplOH S B'.L w w' := by
  have hτ := (GlobalTheory.Unf.LinkGram.link_gram D ρ B B'.L B'.ζ B'.line l).1
  obtain ⟨-, -, -, -, hsym, -⟩ := GlobalTheory.LinkKappa.kappa_props D B.L B'.L S l.τ 1 hτ (l.κ S) (fun _ => rfl)
  rw [symplOH, symplOH, hsym, Int.cast_one, one_mul, mul_neg]
end GlobalTheory.Unf.ContrHeis
