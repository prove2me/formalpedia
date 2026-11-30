-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages.germ_unit_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:30:11.172628+00:00
-- url     : https://prove2.me/submissions/b4c0e463-153d-4e91-b772-f0739252a5f4

import Definitions.hex_78.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ClosureFromSpecMemCompsH
import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
import Definitions.hex_a0.hex_49.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IsOpenAlt
import Definitions.hex_18.hex_cd.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsMulMemOfAlgebraMapLocRingEqZero
import Theorems.hex_dd.hex_82.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_isUnit_algebraMap_locRing_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
noncomputable section
section Loc
variable {m : ℕ}
end Loc
variable {W : Scheme.{0}}
section Chart
variable {s : W ⟶ Spec (.of ℂ)}
private theorem eval_eq_zero_of_mem_of_nontrivial_locRing {m : ℕ} (K : Ideal (MvPolynomial (Fin m) ℂ))
    (p : Fin m → ℂ) [Nontrivial (locRing K p)] : ∀ h ∈ K, eval p h = 0 := by
  intro h hh
  by_contra hne
  have hu : IsUnit (algebraMap _ (locPt p) h) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (locPt p) (ptIdeal p) h).2
      (Ideal.mem_primeCompl_iff.2 fun hk => hne ((RingHom.mem_ker).1 hk))
  have hmem : algebraMap _ (locPt p) h ∈
      Ideal.map (algebraMap (MvPolynomial (Fin m) ℂ) (locPt p)) K := Ideal.mem_map_of_mem _ hh
  have htop := Ideal.eq_top_of_isUnit_mem _ hmem hu
  have h1 : (Ideal.Quotient.mk (Ideal.map (algebraMap (MvPolynomial (Fin m) ℂ) (locPt p)) K)) 1 = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, htop]
    exact Submodule.mem_top
  rw [map_one] at h1
  exact one_ne_zero h1
end Chart
end
end ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
noncomputable section
variable {W : Scheme.{0}}
variable {s : W ⟶ Spec (.of ℂ)}
namespace ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
theorem _root_.solution (P : AffPres s) (y : W) (hy : y ∈ P.V) (hc : IsClosed ({y} : Set W))
    (g : MvPolynomial (Fin P.n) ℂ) :
    IsUnit (W.presheaf.germ P.V y hy (P.secHom g)) ↔ eval (P.coord y hy) g ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := P.exists_stalkEquiv y hy hc
  haveI : Nontrivial (locRing P.K (P.coord y hy)) := ψ.symm.toEquiv.nontrivial
  rw [← isUnit_algebraMap_locRing_iff P.K (P.coord y hy) (eval_eq_zero_of_mem_of_nontrivial_locRing _ _) g,
    ← hψ g]
  exact ⟨fun h => h.map ψ, fun h => by simpa using h.map ψ.symm⟩
end ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
