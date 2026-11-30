-- Prove2me | solution 1 for GlobalTheory.ZH.MinorBundle.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:00:17.084135+00:00
-- url     : https://prove2.me/submissions/1fdc0ff1-3975-4f63-8573-431b98773bc9

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
import Theorems.hex_5f.hex_7a.Thm_GlobalTheory_ZH_MinorBundle_eq_zero_of_divisible
import Theorems.hex_47.hex_fa.Thm_GlobalTheory_ZH_exists_adapted_basis_testLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {M : RatModel o Ω} {U₀ : M.Z.Opens}
  {R' : Subalgebra o Ω} {hR : S.R ≤ R'} {n a : ℕ} {GG : Fin n → S.J → R'}
namespace GlobalTheory.ZH.MinorBundle
theorem _root_.solution [ArithBase o Ω] {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (τ : S.Test p y₀)
    (h : ∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) :
    ∃ L : Matrix S.J S.J (PadicAlgCl p), L.det ≠ 0 ∧ τ.E = Submodule.span (OO p) (Set.range L) ∧
      (τ.yy.ker = ⊤ → ∀ i j, ‖L i j‖ ≤ 1) := by
  obtain ⟨B, l, α, hB, hdet, -, hl, -, -, hE⟩ := GlobalTheory.ZH.exists_adapted_basis_testLattice o Ω S p y₀ τ h
  refine ⟨Matrix.of fun i j => l i * B i j, ?_, hE, fun hker i j => ?_⟩
  · rw [det_mul_column]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => norm_pos_iff.1 (hl i ▸ Real.exp_pos _)) ?_
    exact norm_pos_iff.1 (hdet ▸ one_pos)
  · have h0 : α i = 0 := by
      refine eq_zero_of_divisible (m := S.r * S.N) (by nlinarith [S.N_ge, S.r_pos]) (fun x => ?_) _
      obtain ⟨g, hg⟩ := τ.yy_onto (QuotientAddGroup.mk x)
      have : g ∈ τ.yy.ker := hker ▸ AddSubgroup.mem_top g
      rw [AddMonoidHom.mem_ker, hg, QuotientAddGroup.eq_zero_iff] at this
      exact this
    have h1 : ‖l i‖ = 1 := by rw [hl, h0]; simp
    rw [Matrix.of_apply, norm_mul, h1, _root_.one_mul]
    exact hB i j
end GlobalTheory.ZH.MinorBundle
