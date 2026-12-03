-- Prove2me | solution 1 for P2M_Formalism_L2_Host_DtTied_muTil_rat__5385cf08f6a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:05:36.711155+00:00
-- url     : https://prove2.me/submissions/9b01645f-23c1-497d-8fa5-6bb599c23a3a

import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Theorems.hex_8f.hex_cd.Thm_Formalism_L2_Host_DtTied_muTil_rat
import Theorems.hex_a5.hex_28.Thm_Formalism_L2_Host_hasInf_even_rat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
theorem _root_.solution {D : D7} {C : CharFrame D} (T : DtTied D C) (j : Fin D.R.m) (m : D.R.Psi → ℤ)
    (hm : ∀ g, (m g : ℚ) = eExp D j g) :
    letI := D.host.cmStar
    ∀ (k : D.host.Eˣ) (z : unitary D.host.E), (z : D.host.E) * D.host.conj (k : D.host.E) = k →
      ((D.muTil (j.1 + 1) (D.e1Dt z) : ℂˣ) : ℂ) = ∏ g : D.R.Psi, D.host.emb (g : D.R.GG) (z : D.host.E) ^ m g := by
  intro k z hz
  obtain ⟨n, hn, hinf⟩ := (C.isMu0 j).inf
  have e : n = fun g => 2 * (-m g) := funext fun g => by
    have h0 : (n g : ℚ) = 2 * -eExp D j g := hn g
    rw [← hm g] at h0
    exact_mod_cast h0
  subst e
  rw [T.muTil_rat j k z hz, Units.val_inv_eq_inv_val, hasInf_even_rat hinf k z hz, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun g _ => by rw [zpow_neg, inv_inv]
end DtTied
end Formalism.L2.Host
