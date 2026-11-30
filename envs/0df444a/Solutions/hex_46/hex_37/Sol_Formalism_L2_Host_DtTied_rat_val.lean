-- Prove2me | solution 1 for Formalism.L2.Host.DtTied.rat_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:46.448095+00:00
-- url     : https://prove2.me/submissions/18842b71-4494-4df6-b533-e38986567db9

import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Theorems.hex_5c.hex_a9.Thm_Formalism_L2_Host_isFinIdele_diag
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.L2.Host
namespace DtTied
theorem _root_.solution {D : D7} {C : CharFrame D} (T : DtTied D C) (χ : HChar D.host.E) (f : D.Dt →* ℂˣ)
    (hf : ∀ a : Ideles D.host.E, IsFinIdele a → f (T.eDt a) = χ.1 a) :
    letI := D.host.cmStar
    ∀ (k : D.host.Eˣ) (z : unitary D.host.E), (z : D.host.E) * D.host.conj (k : D.host.E) = k →
      f (D.e1Dt z) = (χ.inf k)⁻¹ := by
  intro k z hz
  have h1 : T.eDt (infDiag k) = 1 := by
    unfold infDiag
    rw [MonoidHom.finsetProd_apply, map_prod]
    exact Finset.prod_eq_one fun w _ => T.inf w _
  have h2 := hf _ (isFinIdele_diag k)
  rw [map_mul, map_inv, h1, inv_one, mul_one, T.rat k z hz, map_mul, map_inv, χ.2.2 k, one_mul] at h2
  exact h2
end DtTied
end Formalism.L2.Host
