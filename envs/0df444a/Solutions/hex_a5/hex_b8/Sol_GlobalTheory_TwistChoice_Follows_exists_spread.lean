-- Prove2me | solution 1 for GlobalTheory.TwistChoice.Follows.exists_spread
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:21:26.259957+00:00
-- url     : https://prove2.me/submissions/3f61a6e1-7582-475e-9c9a-d84a1698ab75

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_f0.hex_76.Thm_GlobalTheory_TwistChoice_Follows_fst_heq
import Theorems.hex_05.hex_23.Thm_GlobalTheory_TwistChoice_Follows_samePlace
import Theorems.hex_b5.hex_28.Thm_GlobalTheory_TwistChoice_ReadsAt_inW1
import Theorems.hex_52.hex_ae.Thm_GlobalTheory_TwistChoice_ReadsAt_of_pair
import Theorems.hex_b4.hex_f9.Thm_GlobalTheory_TwistChoice_ReadsAt_samePlace
import Theorems.hex_c2.hex_63.Thm_GlobalTheory_TwistChoice_ReadsAt_side
import Theorems.hex_5f.hex_7c.Thm_GlobalTheory_TwistChoice_SamePlace_readsAt
import Theorems.hex_6c.hex_cc.Thm_GlobalTheory_TwistChoice_exists_heq
import Theorems.hex_ce.hex_6d.Thm_GlobalTheory_TwistChoice_exists_readsAt_of_pair
import Theorems.hex_40.hex_0e.Thm_GlobalTheory_TwistChoice_exists_sides
import Theorems.hex_b8.hex_5b.Thm_GlobalTheory_TwistChoice_same_basic
import Theorems.hex_4f.hex_4f.Thm_P2M_GlobalTheory_TwistChoice_exists_heq__f789af7baf9d
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable (D : D7)
end GlobalTheory.TwistChoice
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable (D : D7)
variable {D}
end GlobalTheory.TwistChoice
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable (D : D7)
variable {D}
end GlobalTheory.TwistChoice
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable (D : D7)
variable {D}
end GlobalTheory.TwistChoice
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
variable (D : D7)
variable {D}
end GlobalTheory.TwistChoice
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
theorem solution (h : Follows D₀ E₀ D E) (hG : IsGalois ℚ ↥D.LL0) (hc : TwCoverPair D) {A : Finset ℕ}
    {U : Finset (TwPack D₀)} (hU : Shaped A U) :
    ∃ (t : TwPl D → TwPack D) (sd : D.what₂.places.Pl → Bool), (∀ w, ∃ p ∈ U, HEq p (t w)) ∧ SidesOk t sd := by
  obtain ⟨f1, f2, -⟩ := same_basic h.1.gal h.1.set h.1.frm
  have h1 : ∀ w : TwPl D, ∃ q : TwPack D, (∃ p ∈ U, HEq p q) ∧ ∃ b, ReadsAt q.1 b w.1 := fun w => by
    obtain ⟨i, b, hi⟩ := exists_readsAt_of_pair hc w.2
    obtain ⟨i₀, h₀⟩ := exists_heq' f1 i
    obtain ⟨w₀, hw₀, h2⟩ := (h.2.2.2 _ _ h₀).2 (hi.inW1 hG w.2)
    obtain ⟨p, hp, b₀, h3⟩ := hU.2.1 w₀ hw₀
    obtain ⟨q, hq⟩ := exists_heq (α := TwPack D₀) (β := TwPack D) f2 p
    obtain ⟨v, hv, h4⟩ := hi.side hG true
    have h5 : SamePlace i true q.1 b₀ := (h.samePlace h₀ (h.fst_heq hq) _ _).1 (ReadsAt.samePlace (b := true) h2 h3)
    exact ⟨q, ⟨p, hp, hq⟩, (h5.readsAt h4).of_pair hG (hv.symm hG)⟩
  choose t ht ht' using h1
  refine (exists_sides hG t ht' fun w => ?_).elim fun sd hs => ⟨t, sd, ht, hs⟩
  obtain ⟨p, hp, h1⟩ := ht w
  obtain ⟨p', hp', h2⟩ := ht w.conj
  obtain ⟨b, hb⟩ := ht' w
  obtain ⟨b', hb'⟩ := ht' w.conj
  have h3 := hU.2.2.1 p hp p' hp' _ _ ((h.samePlace (h.fst_heq h1) (h.fst_heq h2) _ _).2 ((hb.conj hG).samePlace hb'))
  exact eq_of_heq (h2.symm.trans (h3 ▸ h1))
