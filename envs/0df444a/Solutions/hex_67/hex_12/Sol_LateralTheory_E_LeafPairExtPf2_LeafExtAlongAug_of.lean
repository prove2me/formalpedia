-- Prove2me | solution 1 for LateralTheory.E.LeafPairExtPf2.LeafExtAlongAug_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:32:46.253464+00:00
-- url     : https://prove2.me/submissions/7aa52b71-59f0-4f5c-9b46-d47e60e42be2

import Definitions.hex_ec.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairExtPf
import Definitions.hex_9f.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensExPf
import Definitions.hex_1d.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_PairExtensionOfTensorUniversal
import Theorems.hex_af.hex_39.Thm_LateralTheory_E_LeafTwPairExistsPf_post_mul
import Theorems.hex_4e.hex_99.Thm_LateralTheory_E_LeafTwTensExPf_tau_isTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafPairExtPf2
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafPairExtPf LateralTheory.E.LeafTwPairExistsPf
namespace LateralTheory.E.LeafPairExtPf2
theorem _root_.solution (hup : LeafTensUP) (hext : LeafExtTens) : LeafExtAlongAug := by
  intro q _ i lam
  let σ := LateralTheory.E.LeafTwTensExPf.tau (sgl (tw q 0)) (res _ (tw q i))
  let τ := LateralTheory.E.LeafTwTensExPf.tau (res _ (tw q 0)) (res _ (tw q i))
  have hσ : σ.IsTensor := LateralTheory.E.LeafTwTensExPf.tau_isTensor _ _
  have hτ : τ.IsTensor := LateralTheory.E.LeafTwTensExPf.tau_isTensor _ _
  obtain ⟨u, hu⟩ := hup _ σ hσ lam
  obtain ⟨ι, hι⟩ := hup _ σ hσ (pre τ (resAug (tw q 0)))
  obtain ⟨g, hg⟩ := hext q i σ τ hσ hτ ι hι u
  refine ⟨post τ g, fun U t x b => ?_⟩
  have e : Sec.map (ι.f t) (σ.mul U 0 t t (zero_add t) x b) =
      τ.mul U 0 t t (zero_add t) (Sec.map ((resAug (tw q 0)).f 0) x) b := hι U 0 t t (zero_add t) x b
  rw [post_mul, ← e, map_map, ← HomologicalComplex.comp_f, hg, hu]
end LateralTheory.E.LeafPairExtPf2
