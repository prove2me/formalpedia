-- Prove2me | solution 2 for P2M_Formalism_L2_Col_propZ_col__493b762e9d72
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:04:44.968976+00:00
-- url     : https://prove2.me/submissions/ee284a5c-c209-4d1b-9fbf-5ce8d5d1c30a

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Theorems.hex_f1.hex_07.Thm_Formalism_L2_Col_col_orthMean
import Theorems.hex_14.hex_ca.Thm_Formalism_L2_Col_col_orthMax
import Theorems.hex_ff.hex_e1.Thm_Formalism_L2_Col_propZ_col
import Theorems.hex_ed.hex_4c.Thm_Formalism_L2_Col_slopeLeMax


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory
namespace Formalism.L2.Col
theorem _root_.solution : ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
    (Ch : Chars X Pr R.m) (hX : X.Ok) (_ : Pr.Ok) (_ : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) (a b' L eta S : ℝ),
    NumbersC Pr R u C₀ a b' L eta S → WtWin W u C₀ a b' S → SummandSlopeAtDecoratedLattice W Ch u → MaxSlopeSummandWithConstant W Ch u C₀ →
    (∀ τ, DualSlope X.K (W.lamTrue u 0 τ)) → (∀ τ, MaxSlopeNablaBound X.K (kap_succ R) (W.lamTrue u 0 τ)) →
    ZiiC W u C a b' L S ≤ (Mu0H W Ch hX u).mu ∧ (Mu0H W Ch hX u).muMax ≤ ZiiiC W u C a b' L S := by
  intro C₀ h0
  obtain ⟨C, hC0, hC⟩ := propZ_col C₀ h0
  exact ⟨C, hC0, fun W Ch hX hPr hbig u a b' L eta S hN hW h5 h5' hD h4 =>
    hC W Ch hX u a b' L eta S hN hW (col_orthMean W Ch hX hPr hbig u) (col_orthMax W Ch hX hPr hbig u) h5 h5' hD
      (fun τ => slopeLeMax _ _) h4⟩
end Formalism.L2.Col
