-- Prove2me | solution 1 for WeilConjectures.Etale.B7.isAIC_integralClosure
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:42:45.820611+00:00
-- url     : https://prove2.me/submissions/a58bcb8f-9ef2-41c9-aa37-2fc5fe8a55d8

import Mathlib
import Definitions.hex_23.hex_9b.Def_WeilConjectures_Etale_AbsolutelyIntegrallyClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.isAIC_integralClosure`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.B7

universe u

/-- The integral closure of a ring in an algebraically closed field is absolutely integrally closed -/
theorem _root_.solution (B Ω : Type*) [CommRing B] [Field Ω] [IsAlgClosed Ω]
    [Algebra B Ω] : IsAIC (integralClosure B Ω) := by
  intro f hf hd
  have hdeg : (f.map (algebraMap (integralClosure B Ω) Ω)).degree ≠ 0 := by
    exact (natDegree_pos_iff_degree_pos.1 (by rwa [hf.natDegree_map])).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hzi : IsIntegral (integralClosure B Ω) z :=
    ⟨f, hf, by rwa [IsRoot, eval_map, ← aeval_def] at hz⟩
  have hzB : IsIntegral B z := isIntegral_trans z hzi
  refine ⟨⟨z, hzB⟩, ?_⟩
  apply Subtype.val_injective
  change (algebraMap (integralClosure B Ω) Ω) (f.eval ⟨z, hzB⟩) = 0
  rw [← eval_map_apply]
  exact hz

end WeilConjectures.Etale.B7
end

end
