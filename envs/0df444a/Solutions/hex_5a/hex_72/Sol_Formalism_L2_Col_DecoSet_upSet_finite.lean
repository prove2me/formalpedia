-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.upSet_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:40:31.53646+00:00
-- url     : https://prove2.me/submissions/7a7cf519-0c0d-402f-91c0-231c1c7ad020

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_01.hex_87.Thm_Formalism_L2_Col_Deco_up_congr
import Theorems.hex_0d.hex_ac.Thm_Formalism_L2_Col_exists_finite_reps
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution (d : DecoSet E n ST SG) (P : ST) (q : 𝓞 E) : (d.upSet P q).Finite := by
  obtain ⟨R, hR, hrep⟩ := exists_finite_reps d.2.lat.fg P.1
  have hfin : ((fun r => d.1.up P q r) '' R).Finite := hR.image _
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro d' ⟨x, hx, _, hd'⟩
  obtain ⟨r, hr, hxr⟩ := hrep x hx
  show ∃ r, r ∈ R ∧ d.1.up P q r = d'.1
  exact ⟨r, hr, by rw [hd', Deco.up_congr d.1 P q hxr]⟩
end DecoSet
end Formalism.L2.Col
