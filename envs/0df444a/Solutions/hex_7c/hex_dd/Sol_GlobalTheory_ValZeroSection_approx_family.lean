-- Prove2me | solution 1 for GlobalTheory.ValZeroSection.approx_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:34:08.460339+00:00
-- url     : https://prove2.me/submissions/9d160b36-43fa-4141-9361-60659a632181

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuations
import Definitions.hex_98.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionStatement
import Theorems.hex_dc.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_val_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_07.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_Lift_exists_val_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped WithZero
open GlobalTheory GlobalTheory.ValZeroSection
namespace GlobalTheory.ValZeroSection
theorem _root_.solution {P C : Type} [Finite P] (Ω : C → Type) [∀ Z, Field (Ω Z)] (Zc : P → C)
    (v : ∀ ζ, Valuation (Ω (Zc ζ)) ℤᵐ⁰)
    (hgen : ∀ ζ, ∃ x, v ζ x = WithZero.exp (1 : ℤ))
    (hsep : ∀ ζ ζ', ζ ≠ ζ' → Zc ζ = Zc ζ' →
      ∃ r : ∀ Z, Ω Z, v ζ (r (Zc ζ)) < 1 ∧ v ζ' (r (Zc ζ')) = 1)
    (n : P → ℤ) : ∃ a : ∀ Z, Ω Z, ∀ ζ, v ζ (a (Zc ζ)) = WithZero.exp (n ζ) := by
  classical
  have key : ∀ Z, ∃ x : Ω Z, ∀ (ζ : P) (hζ : Zc ζ = Z), v ζ (cast (congrArg Ω hζ.symm) x) = WithZero.exp (n ζ) := by
    intro Z
    have : Fintype {ζ : P // Zc ζ = Z} := Fintype.ofFinite _
    have hV : ∀ ζ : {ζ : P // Zc ζ = Z}, ∃ V : Valuation (Ω Z) ℤᵐ⁰,
        (∀ x : Ω Z, V x = v ζ.1 (cast (congrArg Ω ζ.2.symm) x)) ∧ (∀ r : ∀ Z, Ω Z, V (r Z) = v ζ.1 (r (Zc ζ.1))) ∧
        ∃ x, V x = WithZero.exp (1 : ℤ) := by
      rintro ⟨ζ, rfl⟩
      exact ⟨v ζ, fun _ => rfl, fun _ => rfl, hgen ζ⟩
    choose V hV1 hV2 hV3 using hV
    obtain ⟨x, hx⟩ := ReciprocityTheory.ChartRestriction.G.Lift.exists_val_eq V hV3 (fun i i' hne he => by
      obtain ⟨r, h1, h2⟩ := hsep i.1 i'.1 (fun e => hne (Subtype.ext e)) (i.2.trans i'.2.symm)
      rw [← hV2 i r] at h1
      rw [← hV2 i' r] at h2
      exact h1.ne (he.eq_one_iff_eq_one.2 h2)) (fun i => n i.1)
    exact ⟨x, fun ζ hζ => (hV1 ⟨ζ, hζ⟩ x).symm.trans (hx ⟨ζ, hζ⟩)⟩
  choose a ha using key
  exact ⟨a, fun ζ => ha (Zc ζ) ζ rfl⟩
end GlobalTheory.ValZeroSection
