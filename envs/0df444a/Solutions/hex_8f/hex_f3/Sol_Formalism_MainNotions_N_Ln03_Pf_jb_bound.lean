-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.jb_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:56:06.415162+00:00
-- url     : https://prove2.me/submissions/16dd1e30-6e5f-4d0a-91f5-ea6579e255d0

import Definitions.hex_6c.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RealisedOfCoordArc
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_a3.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfJumpsBdd
import Theorems.hex_a4.hex_04.Thm_Formalism_MainNotions_N_Ln03_Pf_jb_FilV_anti
import Theorems.hex_63.hex_53.Thm_Formalism_MainNotions_N_Ln03_Pf_jb_FilV_exh
import Theorems.hex_95.hex_ad.Thm_Formalism_MainNotions_N_Ln03_Pf_jb_FilV_sep
import Theorems.hex_08.hex_ae.Thm_Formalism_MainNotions_N_Ln03_Pf_jb_FildR_anti
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03 Module
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (ρ : Representation LL G V) (τ : K →ₐ[Qp] LL) (hfin : FiniteDimensional LL ↥(DdRE PD ρ τ)) :
    ∃ a₀ a₁ : ℤ, ∀ a, IsJumpV PD ρ τ a → a₀ ≤ a ∧ a ≤ a₁ := by
  classical
  set D := DdRE PD ρ τ with hD
  have hFD : ∀ a, FildR PD ρ τ a ≤ D := fun a => inf_le_left

  let bD := Module.finBasis LL ↥D
  have hex : ∀ j, ∃ a, ((bD j : ↥D) : V ⊗[Qp] BdR) ∈ FilV PD (LL := LL) (V := V) a :=
    fun j => jb_FilV_exh PD (LL := LL) (V := V) _
  choose aj haj using hex
  set a₀ : ℤ := -(∑ j, |aj j|) with ha₀
  have ha₀j : ∀ j, a₀ ≤ aj j := by
    intro j
    have h1 : |aj j| ≤ ∑ k, |aj k| :=
      Finset.single_le_sum (f := fun k => |aj k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := neg_abs_le (aj j)
    linarith
  have hlow : ∀ a, a ≤ a₀ → FildR PD ρ τ a = D := by
    intro a ha
    refine le_antisymm (hFD a) (le_inf le_rfl ?_)
    have hspan : (Submodule.span LL (Set.range bD)).map D.subtype = D := by
      rw [bD.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [← hspan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact jb_FilV_anti PD (ha.trans (ha₀j j)) (haj j)

  let f : ℕ → ℕ := fun k => finrank LL ↥(FildR PD ρ τ (k : ℤ))
  have hne : ∃ m, ∃ k, f k = m := ⟨_, 0, rfl⟩
  let m := Nat.find hne
  obtain ⟨k₀, hk₀⟩ := Nat.find_spec hne
  have hmin : ∀ k, m ≤ f k := fun k => Nat.find_min' hne ⟨k, rfl⟩
  have hfinF : ∀ a, FiniteDimensional LL ↥(FildR PD ρ τ a) :=
    fun a => Submodule.finiteDimensional_of_le (hFD a)
  have hstab : ∀ k : ℕ, k₀ ≤ k → FildR PD ρ τ (k : ℤ) = FildR PD ρ τ (k₀ : ℤ) := by
    intro k hk
    have hle : FildR PD ρ τ (k : ℤ) ≤ FildR PD ρ τ (k₀ : ℤ) := jb_FildR_anti PD ρ τ (by exact_mod_cast hk)
    have hr1 : f k ≤ f k₀ := Submodule.finrank_mono hle
    have hr2 := hmin k
    exact Submodule.eq_of_le_of_finrank_eq hle (by show f k = f k₀; omega)
  have hbot : FildR PD ρ τ (k₀ : ℤ) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    apply jb_FilV_sep PD (LL := LL) (V := V) x
    intro a
    rcases le_total a (k₀ : ℤ) with h | h
    · exact jb_FilV_anti PD (LL := LL) (V := V) h hx.2
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg k₀) h)
      have hk : k₀ ≤ k := by exact_mod_cast h
      rw [← hstab k hk] at hx
      exact hx.2
  have hhigh : ∀ a, (k₀ : ℤ) ≤ a → FildR PD ρ τ a = ⊥ := fun a ha =>
    eq_bot_iff.mpr (hbot ▸ jb_FildR_anti PD ρ τ ha)
  refine ⟨a₀, (k₀ : ℤ) - 1, fun a ha => ⟨?_, ?_⟩⟩
  · by_contra hlt
    exact ha (by rw [hlow a (by omega), hlow (a + 1) (by omega)])
  · by_contra hlt
    exact ha (by rw [hhigh a (by omega), hhigh (a + 1) (by omega)])
end Formalism.MainNotions.N.Ln03.Pf
