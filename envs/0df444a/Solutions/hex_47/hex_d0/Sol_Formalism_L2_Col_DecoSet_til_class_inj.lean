-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.til_class_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:40:41.794036+00:00
-- url     : https://prove2.me/submissions/fbd93e50-2423-4814-a659-c00e2267ab36

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_39.hex_94.Thm_Formalism_L2_Col_DecoSet_til_val
import Theorems.hex_81.hex_1e.Thm_Formalism_L2_Col_DecoSet_til_smul
import Theorems.hex_fe.hex_d9.Thm_Formalism_L2_Col_til_fix_eLast
import Theorems.hex_f3.hex_6c.Thm_Formalism_L2_Col_exists_extU_of_fix
import Theorems.hex_3b.hex_09.Thm_Formalism_L2_Col_Deco_til_injective
import Theorems.hex_bd.hex_27.Thm_Formalism_L2_Col_DecoSet_smul_val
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
theorem _root_.solution (hconj : ∀ (τ : E →+* ℂ) (a : E), τ (star a) = starRingEnd ℂ (τ a))
    (hbig : 2 ^ Module.finrank ℚ E < ∏ P ∈ ST, Ideal.absNorm P.asIdeal) {pi : 𝓞 E}
    (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal)
    (d₁ d₂ : DecoSet E n ∅ SG) (γ : UF E (n + 1)) (h : GLG E n SG)
    (H : (γ, extG h) • DecoSet.til (ST := ST) pi d₁ = DecoSet.til (ST := ST) pi d₂) :
    ∃ γ' : UF E n, γ = extU γ' ∧ (γ', h) • d₁ = d₂ := by
  have H1 : (d₁.1.til (ST := ST) pi).act γ.1 (extG h) = d₂.1.til (ST := ST) pi := by
    have := congrArg Subtype.val H
    rwa [DecoSet.smul_val, DecoSet.til_val _ hT hG, DecoSet.til_val _ hT hG] at this
  obtain ⟨γ', rfl⟩ := exists_extU_of_fix γ (til_fix_eLast hconj hbig hT γ.2 H1)
  refine ⟨γ', rfl, ?_⟩
  rw [← DecoSet.til_smul (γ', h) d₁ hT hG] at H
  apply Subtype.ext
  have H2 := congrArg Subtype.val H
  rw [DecoSet.til_val _ hT hG, DecoSet.til_val _ hT hG] at H2
  exact Deco.til_injective ((γ', h) • d₁).2 d₂.2 H2
end DecoSet
end Formalism.L2.Col
