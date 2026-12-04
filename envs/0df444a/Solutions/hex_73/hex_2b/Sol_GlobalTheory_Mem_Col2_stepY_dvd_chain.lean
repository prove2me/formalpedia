-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.stepY_dvd_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:50:54.825638+00:00
-- url     : https://prove2.me/submissions/6eed2e16-8760-4ed6-95ee-79c6806db3a8

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_2f.hex_3d.Thm_GlobalTheory_Mem_Col2_stepY_dvd
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_Mem_Col2_N_mem_gamRanks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K)))
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} (hX : X.Ok) (i : ℕ) (hi : i ≤ R.m) (y : Ys X (R.N i))
    (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K (R.N i) SG) (Θ : β → LevQFam X.E X.K (R.N i) Q)
    (pref : DecoF X.E (R.N i) ST SG Q → Prop) (h0 : i = 0 → (stepY ST y β Λ Θ pref).Free) (c : (stepY ST y β Λ Θ pref).Cl) :
    Nat.card ((stepY ST y β Λ Θ pref).Stab c) ∣ DGam X.E R := by
  rcases Nat.eq_zero_or_pos i with h | h
  · have : Subsingleton ((stepY ST y β Λ Θ pref).Stab c) :=
      ⟨fun a b => Subtype.ext ((h0 h c.1 a.1 _ a.2).trans (h0 h c.1 b.1 _ b.2).symm)⟩
    rw [Nat.card_unique]
    exact one_dvd _
  · exact stepY_dvd y β Λ Θ pref hX R (N_mem_gamRanks R h hi) c.1 _
end GlobalTheory.Mem.Col2
