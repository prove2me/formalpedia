-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.lemmaA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:39:42.214101+00:00
-- url     : https://prove2.me/submissions/7c0d4d15-bd56-4597-9a07-027a413b9727

import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Definitions.hex_11.hex_5b.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_DevTorsion
import Definitions.hex_0f.hex_09.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InverseOperatorFromInjectivity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatLemmaA := by
  intro ℓ Bm _ Am T hsat hcl hT hstep x hx
  apply hcl
  intro n
  induction n with
  | zero => exact ⟨0, Am.zero_mem, x, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, b, hab⟩ := ih
    have hsatn : ∀ (k : ℕ) (y : Bm), (ℓ ^ k) • y ∈ Am → y ∈ Am := by
      intro k
      induction k with
      | zero => intro y hy; simpa using hy
      | succ k ihk =>
        intro y hy
        apply hsat
        apply ihk
        rw [smul_smul, ← pow_succ]; exact hy
    have h1 : (ℓ ^ n) • T b ∈ Am := by
      have : (ℓ ^ n) • T b = T x - T a := by rw [hab, map_add, map_nsmul]; abel
      rw [this]; exact Am.sub_mem hx (hT a ha)
    obtain ⟨a', ha', b', hab'⟩ := hstep b ⟨T b, hsatn n _ h1, 0, by simp⟩
    refine ⟨a + (ℓ ^ n) • a', Am.add_mem ha (Am.nsmul_mem ha' _), b', ?_⟩
    rw [hab, hab', smul_add, smul_smul, ← pow_succ, add_assoc]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
