-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.SubdegMax.subDeg_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:25:57.267136+00:00
-- url     : https://prove2.me/submissions/525357dd-e89b-4677-9cb5-7fee01a035fd

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_87.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeMonoLatticeLeStatement
import Definitions.hex_0d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundlesStatement
import Definitions.hex_38.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeNonposTrivialLatticeStatement
import Definitions.hex_c6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeBotAndMaxExists
import Theorems.hex_eb.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SubdegMax_isLatOf_latOf
import Theorems.hex_34.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SubdegMax_isBun_scale
import Theorems.hex_a2.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SubdegMax_deg_scale
import Theorems.hex_eb.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SubdegMax_exists_scale
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_isLatOf_latOf
import Theorems.hex_37.hex_98.Thm_GlobalTheory_T_degree_mono_lattice_le
import Theorems.hex_e7.hex_e4.Thm_GlobalTheory_T_sub_and_quotient_bundles
import Theorems.hex_ea.hex_19.Thm_GlobalTheory_T_sub_degree_nonpos_trivial_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SubdegMax
variable {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V] [Module K V]
namespace GlobalTheory.CompanionTheory.Ar.Crv.SubdegMax
theorem _root_.solution [FiniteDimensional K V] (L : C.I → AddSubgroup V) (h : IsBun C L) :
    ∃ B : ℤ, ∀ W : Submodule K V, subDeg C L W ≤ B := by
  classical
  obtain ⟨b, hb⟩ := h.2
  have key : ∀ i, ∃ c : Kˣ, (IsLatOf C i b (L i) → c = 1) ∧ 1 ≤ C.v i c ∧
      ∀ x ∈ L i, ((c⁻¹ : Kˣ) : K) • x ∈ latOf C i b := by
    intro i
    by_cases hi : IsLatOf C i b (L i)
    · refine ⟨1, fun _ => rfl, by simp, fun x hx => ?_⟩
      rw [inv_one, Units.val_one, one_smul]
      exact (hi x).1 hx
    · obtain ⟨b', hb'⟩ := h.1 i
      obtain ⟨c, h1, h2⟩ := exists_scale C i b hb'
      exact ⟨c, fun h' => absurd h' hi, h1, h2⟩
  choose c hc1 hc2 hc3 using key
  have hc : {i | c i ≠ 1}.Finite := hb.subset fun i hi h' => hi (hc1 i h')
  have h0 : IsBun C (fun i => latOf C i b) :=
    ⟨fun i => ⟨b, isLatOf_latOf C i b⟩, b, by simp [isLatOf_latOf]⟩
  set S : ℤ := ∑ᶠ i, (C.w i : ℤ) * WithZero.log (C.v i (c i)) with hS
  have hS0 : 0 ≤ S := by
    refine finsum_nonneg fun i => mul_nonneg (Int.natCast_nonneg _) ?_
    have h1 : C.v i (c i) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (c i).ne_zero
    have := (WithZero.log_le_log one_ne_zero h1).2 (hc2 i)
    simpa using this
  refine ⟨(Module.finrank K V : ℤ) * S, fun W => ?_⟩
  have hW := (GlobalTheory.T.sub_and_quotient_bundles K C V _ W h0).1
  have e1 := GlobalTheory.T.degree_mono_lattice_le K C W (sub C L W) (scale C (sub C (fun i => latOf C i b) W) c)
    (GlobalTheory.T.sub_and_quotient_bundles K C V _ W h).1 (isBun_scale C c hc hW) (fun i x hx => hc3 i x hx)
  have e2 := deg_scale C c hc hW
  have e3 := GlobalTheory.T.sub_degree_nonpos_trivial_lattice K C V _ b (fun i => latOf C i b) W (fun i => isLatOf_latOf C i b)
  have e4 : (Module.finrank K W : ℤ) * S ≤ (Module.finrank K V : ℤ) * S :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast W.finrank_le) hS0
  unfold subDeg at e3 ⊢
  rw [← hS] at e2
  linarith
end GlobalTheory.CompanionTheory.Ar.Crv.SubdegMax
