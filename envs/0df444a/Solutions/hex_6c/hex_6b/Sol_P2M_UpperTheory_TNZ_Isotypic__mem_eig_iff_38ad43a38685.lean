-- Prove2me | solution 1 for P2M_UpperTheory_TNZ_Isotypic__mem_eig_iff_38ad43a38685
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T11:53:23.323854+00:00
-- url     : https://prove2.me/submissions/fe03b970-7573-4ab1-904f-05c46061fed6

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_a4.hex_9f.Thm_P2M_UpperTheory_TNZ_Isotypic__Rg_elt_fbb23188f552
import Theorems.hex_5b.hex_7c.Thm_P2M_UpperTheory_TNZ_Isotypic__chig_elt_5f705bc37895
import Theorems.hex_59.hex_86.Thm_P2M_UpperTheory_TNZ_Isotypic__exists_elt_c891aefcd7f1
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_LocM_Per_Rel_elt
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_ac.hex_4f.Thm_GlobalTheory_TwoStepUnipotent_exists_elt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace UpperTheory.TNZ.Isotypic₂
theorem _root_.solution (a : WDRep h V) {m : ℕ} (ψ : Fin m → Weil h →* ℂˣ) (b : Fin m) {v : V} :
    v ∈ eigSub (Rg a ψ) (chig a ψ b) ↔ ∀ t : Ine (F := E) A, a.ρ (ineIncl h t) v = (ψ b (ineIncl h t) : ℂ) • v := by
  constructor
  · intro hv t
    have := hv (elt a ψ t)
    rwa [Rg_elt, chig_elt] at this
  · intro hv g
    obtain ⟨t, rfl⟩ := exists_elt a ψ g
    rw [Rg_elt, chig_elt]
    exact hv t
end UpperTheory.TNZ.Isotypic₂
