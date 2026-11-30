-- Prove2me | solution 1 for UpperTheory.V.Two.infRk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:57:09.191656+00:00
-- url     : https://prove2.me/submissions/f4cdff53-0a48-47c4-8d59-5add0b9ce497

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_e3.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CardUnion
import Definitions.hex_cb.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_XdualExt
import Definitions.hex_a8.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_RestrMem
import Definitions.hex_3f.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevUAnti
import Theorems.hex_8c.hex_cc.Thm_KStar_TotallyRealRoots_princ_anti
import Theorems.hex_5c.hex_0a.Thm_UpperTheory_V_Base_cycU_le_levU
import Theorems.hex_5b.hex_a2.Thm_UpperTheory_V_Kum_restrMem
import Theorems.hex_d4.hex_4e.Thm_UpperTheory_V_Kum_xdualExt
import Theorems.hex_20.hex_34.Thm_UpperTheory_V_Two_cardUnion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise
namespace UpperTheory.V.Two
theorem _root_.solution :
    ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (N r : ℕ) (U : Subgroup (G F Ω)), N ≠ 0 → IsClosed (U : Set (G F Ω)) → (∀ n, 2 ≤ n → XRk l N (levU l U n) r) → XRk l N (cycU l U) r := by
  intro F Ω _ _ _ _ _ l _ N r U hN hU h
  have anti : ∀ {m n : ℕ}, m ≤ n → levU l U n ≤ levU l U m := fun hmn =>
    inf_le_inf_left _ (Subgroup.comap_mono (KStar.TotallyRealRoots.princ_anti hmn))
  have down : ∀ {m n : ℕ} (hmn : m ≤ n) (ψ : ↥(levU l U m) → ZMod l),
      ψ ∈ XDual N (levU l U m) (ZMod l) (ZMod l) →
      restr (ZMod l) (ZMod l) (anti hmn) ψ ∈ XDual N (levU l U n) (ZMod l) (ZMod l) := by
    intro m n hmn ψ hψ
    exact (restrMem F Ω N _ _ (anti hmn) (ZMod l) (ZMod l) 1).1 (Submodule.mem_map_of_mem hψ)
  have comp : ∀ {m n : ℕ} (hmn : m ≤ n) (ψ : ↥(levU l U m) → ZMod l),
      restr (ZMod l) (ZMod l) (cycU_le_levU l U n) (restr (ZMod l) (ZMod l) (anti hmn) ψ)
        = restr (ZMod l) (ZMod l) (cycU_le_levU l U m) ψ := fun _ _ => rfl
  unfold XRk
  let X := XDual N (cycU l U) (ZMod l) (ZMod l)
  let S : ℕ → Set X := fun n => {φ | ∃ ψ ∈ XDual N (levU l U (n + 2)) (ZMod l) (ZMod l),
    restr (ZMod l) (ZMod l) (cycU_le_levU l U (n + 2)) ψ = (φ : ↥(cycU l U) → ZMod l)}
  apply cardUnion X S
  · intro m n hmn φ hφ
    obtain ⟨ψ, hψ, e⟩ := hφ
    have hmn' : m + 2 ≤ n + 2 := by omega
    exact ⟨_, down hmn' ψ hψ, (comp hmn' ψ).trans e⟩
  · intro φ
    obtain ⟨n, ψ, hψ, e⟩ := xdualExt F Ω l N U (ZMod l) (ZMod l) hN hU φ.1 φ.2
    have hn : n ≤ n + 2 := by omega
    exact ⟨n, _, down hn ψ hψ, (comp hn ψ).trans e⟩
  · intro n
    obtain ⟨hfin, hcard⟩ := h (n + 2) (by omega)
    let f : ↥(XDual N (levU l U (n + 2)) (ZMod l) (ZMod l)) → X := fun ψ =>
      ⟨restr (ZMod l) (ZMod l) (cycU_le_levU l U (n + 2)) ψ.1,
        (restrMem F Ω N _ _ (cycU_le_levU l U (n + 2)) (ZMod l) (ZMod l) 1).1
          (Submodule.mem_map_of_mem ψ.2)⟩
    have hsub : S n ⊆ Set.range f := by
      rintro φ ⟨ψ, hψ, e⟩
      exact ⟨⟨ψ, hψ⟩, Subtype.ext e⟩
    refine ⟨((Set.finite_range f).subset hsub).to_subtype, ?_⟩
    calc Nat.card (S n) ≤ Nat.card (Set.range f) := Nat.card_mono (Set.finite_range f) hsub
      _ ≤ Nat.card ↥(XDual N (levU l U (n + 2)) (ZMod l) (ZMod l)) := Finite.card_range_le f
      _ ≤ l ^ r := hcard
end UpperTheory.V.Two
