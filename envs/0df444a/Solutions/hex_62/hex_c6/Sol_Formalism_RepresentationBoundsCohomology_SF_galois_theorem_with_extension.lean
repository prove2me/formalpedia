-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.galois_theorem_with_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:47:03.611929+00:00
-- url     : https://prove2.me/submissions/8dfea891-45ab-465e-bf2e-21cd8e0c9f64

import Definitions.hex_13.hex_f8.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_RealDisplayAllWAOf
import Definitions.hex_51.hex_ee.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_IdempotentRankOneAtPoint
import Definitions.hex_0c.hex_8d.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithExtension
import Theorems.hex_b4.hex_83.Thm_Formalism_RepresentationBoundsCohomology_SF_galois_theorem_primitive_data
import Theorems.hex_36.hex_a4.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcSplit
import Theorems.hex_48.hex_20.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_blockPoly_map
import Theorems.hex_0a.hex_15.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_bridge
import Theorems.hex_60.hex_03.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_splitExt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution : GaloisTheoremWithExtension := by
  intro ℓ _ O _ _ _ _ X _ T d _ _ Ek Ω _ _ _ _ _ r π t ht bl χ₁ ε g₀ hyp L ϖ hϖ
  obtain ⟨eB, e₁, s, hAB, hall⟩ := galois_theorem_primitive_data ℓ O X T d Ek Ω r π t ht bl χ₁ ε g₀ hyp L ϖ hϖ
  refine ⟨eB, e₁, s, hAB, ?_⟩
  obtain ⟨hI, ⟨m, jj, a, hja, hs⟩, hsep⟩ := hAB
  obtain ⟨-, b2, b3, -⟩ := bridge O X T d (Ω ≃ₐ[Ek] Ω) r π eB hI.1 hI.2.2.1 m jj a hja (ϖ ^ L)
  rw [← hs] at b2 b3
  let ι : O →+* FractionRing O := algebraMap O (FractionRing O)
  have hι : Function.Injective ι := IsFractionRing.injective O (FractionRing O)
  have hmon : ∀ x, (blockPoly (eB x) (eB x * r g₀ x * eB x + s x)).Monic := by
    intro x
    have hbb : eB x * eB x = eB x := congrFun hI.2.2.1 x
    have hbs : eB x * s x = s x := congrFun b2 x
    have hsb : s x * eB x = s x := congrFun b3 x
    refine Polynomial.monic_of_injective hι ?_
    rw [blockPoly_map]
    refine (bcSplit (FractionRing O) d _ _ t ?_ ?_ ?_ (hI.2.2.2.2.2.2.1 x)).1
    · rw [← Matrix.map_mul, hbb]
    · rw [← Matrix.map_mul, mul_add, ← mul_assoc, ← mul_assoc, hbb, hbs]
    · rw [← Matrix.map_mul, add_mul, mul_assoc, hbb, hsb]
  obtain ⟨O', i1, i2, i3, i4, i5, i6, e, he, hspl⟩ := splitExt O X
    (fun x => blockPoly (eB x) (eB x * r g₀ x * eB x + s x)) hmon
    (fun x => by rw [blockPoly_map]; exact hsep x)
  exact ⟨O', i1, i2, i3, i4, i5, i6, e, he, hall O' e he hspl⟩
end Formalism.RepresentationBoundsCohomology.SF
