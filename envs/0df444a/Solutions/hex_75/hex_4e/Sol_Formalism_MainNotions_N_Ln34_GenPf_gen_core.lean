-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.GenPf.gen_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:09:21.176429+00:00
-- url     : https://prove2.me/submissions/e02b68ad-9b55-409e-9dc2-20095ee40699

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
import Theorems.hex_20.hex_9b.Thm_Formalism_MainNotions_N_Ln34_GenPf_card_emb
import Theorems.hex_4f.hex_a4.Thm_Formalism_MainNotions_N_Ln34_GenPf_goodCoeffs
import Theorems.hex_5a.hex_3b.Thm_Formalism_MainNotions_N_Ln34_GenPf_lift_gens
import Theorems.hex_f6.hex_b8.Thm_Formalism_MainNotions_N_Ln34_GenPf_arith
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.GenPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 800000
namespace Formalism.MainNotions.N.Ln34.GenPf
theorem _root_.solution (LT : LocTheory) (hgen : H1fGeneratorBoundAll LT) (hfon : FontaineRegularity LT) (l : ℕ) [Fact l.Prime]
    (hl : l ≠ 2) (K LL : FinExt l) (hg : Good K 1 LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL))
    (r : ℕ) (hc : IsCrys ((LT l).PD K) T.ρ) (hr : finrank ↥LL.1 T.V = r) :
    ∃ s : Finset (↥(GK K) → T.V),
      s.card ≤ 2 * ((finrank ℚ_[l] ↥(K0 K) * finrank ↥(K0 K) ↥K.1 + 1) * r) ∧
      Submodule.span ↥(OL LL) (s : Set (↥(GK K) → T.V)) ⊔ latticeCoboundaries T.L = latticeFiniteCocycles ((LT l).PD K) T.L := by
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  letI : Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) := Fintype.ofFinite _
  haveI : IsTopologicalAddGroup T.V := IsModuleTopology.topologicalAddGroup ↥LL.1 T.V
  have H := hgen l hl K LL hg T
  obtain ⟨s, hspan, hcard⟩ := H (goodCoeffs (LT l) K LL hg T) hc T.cont
  obtain ⟨t, ht, heq⟩ := lift_gens ((LT l).PD K) T.cont T.L s hspan
  refine ⟨t, ?_, heq⟩
  have hsum : ∑ τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1,
      ((finrank ↥LL.1 ↥(DdRE ((LT l).PD K) T.ρ τ) : ℤ) - finrank ↥LL.1 ↥(FildR ((LT l).PD K) T.ρ τ 0))
      ≤ ∑ _τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1, (r : ℤ) := by
    apply Finset.sum_le_sum
    intro τ _
    have h1 := ((hfon l K LL T).2 τ).2
    rw [hr] at h1
    have h2 : (0 : ℤ) ≤ finrank ↥LL.1 ↥(FildR ((LT l).PD K) T.ρ τ 0) := Int.natCast_nonneg _
    have h3 : (finrank ↥LL.1 ↥(DdRE ((LT l).PD K) T.ρ τ) : ℤ) ≤ r := by exact_mod_cast h1
    linarith
  have hS := hsum.trans (le_of_eq (by
    rw [Finset.sum_const, Finset.card_univ, card_emb K LL hg, nsmul_eq_mul]))
  have hV : (finrank ↥LL.1 T.V : ℤ) = r := by exact_mod_cast hr
  rw [hV] at hcard
  have h0' : finrank ↥LL.1 ↥(H0V T.ρ) ≤ r := hr ▸ Submodule.finrank_le _
  exact arith ht hcard h0' hS
end Formalism.MainNotions.N.Ln34.GenPf
