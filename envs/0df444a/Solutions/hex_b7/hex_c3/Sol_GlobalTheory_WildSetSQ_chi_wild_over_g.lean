-- Prove2me | solution 1 for GlobalTheory.WildSetSQ.chi_wild_over_g
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:32:09.101589+00:00
-- url     : https://prove2.me/submissions/88c6fc22-3773-4368-a447-3f589f081e6b

import Mathlib
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSubOneEq
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_fb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalCompatibilityAtTypes
import Theorems.hex_17.hex_50.Thm_GlobalTheory_TameGenPowers_wild_mem_Ine
import Theorems.hex_bb.hex_9a.Thm_GlobalTheory_WildKill_not_lt_one_of_coprime
import Theorems.hex_2f.hex_bb.Thm_GlobalTheory_WildSetSQ_char_eq_one_of_wild
import Theorems.hex_68.hex_55.Thm_GlobalTheory_WildSetSQ_coprime_pred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.WildSetSQ
theorem solution (D : D7) (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E)) (hS : v ∈ D.nd.S i)
    (k : Fin 2) (hk : v ∈ placesOver D.host.E (D.host.g k)) (σ : GE D.nd)
    (hσ : σ ∈ wildSet D.nd (D.nd.plOm.1 v)) : D.nd.chi i 1 σ = 1 := by
  have hvl : v ∉ placesOver D.host.E (D.nd.l i) := D.nd.SQ_l i v (Or.inl hS)
  have hvQ : v ∉ D.nd.Q i := Finset.disjoint_left.1 (D.nd.SQ_disj i) hS
  have hpl := D.nd.plOm.2 v
  have hI : σ ∈ Ine (F := D.host.E) (D.nd.plOm.1 v) := GlobalTheory.TameGenPowers.wild_mem_Ine hσ
  have hψ : D.ntw.psiL i σ = 1 := by
    by_contra h
    exact hvQ ((D.ntw.psiL_ram i v _ hpl).1 ⟨σ, hI, h⟩)
  have hl : D.ntw.l (D.ntw.twOf i) = D.nd.l i := D.ntw.twOf_l i
  have ht := D.ntw.twistCharacterFamily_tame (D.ntw.twOf i) (D.nd.j i) (D.ntw.twSide i) k v hk (by rw [hl]; exact hvl) _ hpl σ hI
  have hpow : D.nd.chi i 1 σ ^ (D.host.g k - 1) = 1 := by
    rw [D.ntw.chi_tw i, MonoidHom.mul_apply, hψ, mul_one, MonoidHom.comp_apply, ← map_pow, ht, map_one]
  have := D.nd.trO i
  have hgv : (D.nd.plOm.1 v).valuation ((D.host.g k : ℕ) : D.nd.Om) < 1 := by
    have h1 : ((D.host.g k : ℕ) : 𝓞 D.host.E) ∈ v.asIdeal := hk
    have h2 := (hpl _).2 h1
    simpa using h2
  exact char_eq_one_of_wild (D.nd.plOm.1 v) (D.nd.O_adic i) (D.nd.chi i 1) (D.nd.chi_cont i 1) σ hσ _
    (GlobalTheory.WildKill.not_lt_one_of_coprime _ (coprime_pred _ (D.host.g_prime k).one_lt.le) hgv) hpow
