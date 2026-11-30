-- Prove2me | solution 1 for Formalism.L2.mem_cc_iff_pts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:11:38.735289+00:00
-- url     : https://prove2.me/submissions/7d883e83-a269-448a-a559-582f27cc9fe8

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Theorems.hex_bf.hex_a2.Thm_Formalism_L2_mem_cc_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2
variable (D : D7)
namespace Formalism.L2
theorem _root_.solution (i : D.nd.Loc) (f : D.nd.T i) :
    f ∈ D.nd.cc i ↔ ∀ φ : D.nd.T i →ₐ[D.nd.O i] D.nd.O i,
      (ptsNd D i).symm φ ∉ Formalism.MainNotions.N.ZN D.nd D.naut i → φ f = 0 := by
  rw [mem_cc_iff]
  constructor
  · intro h φ hφ
    have h1 := h _ hφ
    rw [← ptsNd_apply, Equiv.apply_symm_apply] at h1
    exact h1
  · intro h x hx
    have h1 := h (ptsNd D i x) (by rwa [Equiv.symm_apply_apply])
    rwa [ptsNd_apply] at h1
end Formalism.L2
