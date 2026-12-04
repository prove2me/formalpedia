-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Jet.famJet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:03:40.622431+00:00
-- url     : https://prove2.me/submissions/1f2b078c-0add-47c1-8646-f8bedfd93883

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_ca.hex_77.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_ev_Phi
import Theorems.hex_2d.hex_a3.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_sum
import Theorems.hex_cf.hex_04.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_mul
import Theorems.hex_62.hex_1c.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_Xw_JF
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_base_JF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Jet
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx2.Jet
theorem _root_.solution (l : ℕ) (L : LevelData (A P (DQ P)) P.r) (hL : IsModelLevel P (DQ P) L) (j : M.Ty P → SmQ P.r P.TT)
    (lam : Fin (P.k + 2 * P.r + 1) → ℝ) (α β Lb : ℝ) (c : LE.Cut) (Ntot N : ℕ) :
    ((sysQ P l L j lam α β Lb c Ntot).fam N).Jet := by
  intro Y _
  have hX := Xw_JF P l hL (base_JF P j) (List.ofFn Y)
  have hJ : ∀ a : Iota P N, ∃ (n : ℕ) (qs : Fin n → ℕ) (cc : Fin n → SmQ P.r P.TT), ∀ φ, LE.SmoothLog φ →
      ∀ x, Xw P l L (LE.mulF (baseQ P) φ (ju P j)) (List.ofFn Y) x (cast (iota_len P N Y) a) =
        ∑ t, ((LE.ld (qs t) φ (Gq P x) : ℝ) : ℂ) * evQ P (cc t) x := by
    intro a
    obtain ⟨F, ⟨n, qs, cc, hF⟩, h⟩ := hX (cast (iota_len P N Y) a)
    refine ⟨n, qs, cc, fun φ hφ x => ?_⟩
    refine (h φ hφ x).trans ?_
    rw [hF φ hφ, evQ_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [evQ_mul, ev_Phi P hφ]
  choose n qs cc hcc using hJ
  refine ⟨Finset.univ.sup fun a => Finset.univ.sup (qs a),
    fun q ω a => ∑ t ∈ Finset.univ.filter (fun t => qs a t = q), evQ P (cc a t) ω, fun φ hφ ω a => ?_⟩
  show Xw P l L (LE.mulF (baseQ P) φ (ju P j)) (List.ofFn Y) ω (cast (iota_len P N Y) a) = _
  rw [hcc a φ hφ ω]
  have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin (n a))),
      qs a t ∈ Finset.range ((Finset.univ.sup fun a => Finset.univ.sup (qs a)) + 1) := fun t _ =>
    Finset.mem_range.2 (Nat.lt_succ_of_le ((Finset.le_sup (f := qs a) (Finset.mem_univ t)).trans
      (Finset.le_sup (f := fun a => Finset.univ.sup (qs a)) (Finset.mem_univ a))))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [(Finset.mem_filter.1 ht).2]
  rfl
end Formalism.FourierDecayAlt.P.MAx2.Jet
