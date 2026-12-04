-- Prove2me | solution 1 for Formalism.L2.Col.GSD.nbr_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:14:17.85826+00:00
-- url     : https://prove2.me/submissions/27865ee9-b3bf-4d76-801a-e614e32ae305

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_6e.hex_8d.Thm_Formalism_L2_Col_GSD_exists_delta
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
namespace Formalism.L2.Col
namespace GSD
theorem _root_.solution [Nontrivial S.V] (h : S.Ok) (hf : S.Free) (A : Module.End K S.EqFun) (nb : S.D → Finset S.D)
    (hA : ∀ (φ : S.EqFun) (d : S.D), ((A φ : S.EqFun) : S.D → S.V) d = ∑ d' ∈ nb d, (φ : S.D → S.V) d')
    {d d0 : S.D} (hd0 : d0 ∈ nb d) (hinj : ∀ d' ∈ nb d, S.cls d' = S.cls d0 → d' = d0) : A ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : S.V)
  obtain ⟨φ, h1, h2⟩ := S.exists_delta h hf d0 v
  intro h0
  have h3 := hA φ d
  rw [h0, Finset.sum_eq_single d0 (fun d' hd' hne => h2 d' fun hc => hne (hinj d' hd' hc))
    (fun hn => absurd hd0 hn), h1] at h3
  exact hv h3.symm
end GSD
end Formalism.L2.Col
