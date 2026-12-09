-- Prove2me | solution 1 for PPSLattice.corollary_4_30_of_native_and_primitives
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:17:02.759624+00:00
-- url     : https://prove2.me/submissions/aae008c1-395d-4aca-8f9a-3f283f57b9b4

import Theorems.hex_c4.hex_94.Thm_PPSLattice_homomorphic_evaluation
import Theorems.hex_45.hex_2b.Thm_PPSLattice_claim_4_11
import Theorems.hex_2c.hex_b4.Thm_PPSLattice_construction46_finite_coin_realization_with_positive_smudging
import Theorems.hex_37.hex_32.Thm_PPSLattice_pps_construction46_security_of_hybrid_reductions

open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

private theorem transfer_negligible {u v : ℕ → ℝ}
    (hu : NoisyOWMPC.Negligible u) (hv : NoisyOWMPC.Negligible v)
    (w : ℕ → ℝ) (hw : ∀ lam, 0 ≤ w lam) (hle : ∀ lam, w lam ≤ u lam + v lam) :
    NoisyOWMPC.Negligible w := by
  refine ⟨hw,?_⟩
  intro c hc
  obtain ⟨s,hs⟩ := hu.2 (c+1) (by linarith)
  obtain ⟨t,ht⟩ := hv.2 (c+1) (by linarith)
  refine ⟨max 2 (max s t),?_⟩
  intro lam hLam
  have h₂ : (2 : ℝ) ≤ lam := by exact_mod_cast (le_max_left _ _).trans hLam
  have hPos : (0 : ℝ) < lam := by linarith
  have hST := (le_max_right 2 _).trans hLam
  calc
    w lam ≤ u lam + v lam := hle lam
    _ ≤ 2*(lam : ℝ)^(-(c+1)) := by
      linarith [hs lam ((le_max_left s t).trans hST),ht lam ((le_max_right s t).trans hST)]
    _ ≤ (lam : ℝ)*(lam : ℝ)^(-(c+1)) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = (lam : ℝ)^(-c) := by
      conv_lhs => lhs; rw [← Real.rpow_one (lam : ℝ)]
      rw [← Real.rpow_add hPos]
      congr 1
      ring

private theorem transfer_game (payload : Bool) (E E' : PPS)
    (secure : ∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible fun lam => |((ppsGame payload E' A lam) true).toReal-1/2|)
    (sim : ∀ A : RestrictedDec.Adversary, A.Valid → ∃ B : RestrictedDec.Adversary, B.Valid ∧
      NoisyOWMPC.Negligible fun lam =>
        |((ppsGame payload E A lam) true).toReal-((ppsGame payload E' B lam) true).toReal|) :
    ∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible fun lam => |((ppsGame payload E A lam) true).toReal-1/2| := by
  intro A hA
  obtain ⟨B,hB,hGap⟩ := sim A hA
  exact transfer_negligible hGap (secure B hB) _ (fun _ => abs_nonneg _) (fun _ => abs_sub_le _ _ _)

/-- Corollary 4.30 after instantiating both primitives and the precise
uniform computational reductions. All other construction obligations are imported. -/
theorem solution (ε : ℝ) (q χ : ℕ → ℕ) (hε : 0 < ε) (hε2 : ε < 1/2)
    (hreg : LWERegime ε q χ) (hLWE : LWEHard q χ)
    (hPrimitives : ∃ F : SEPRF, F.Efficient ∧ F.IsSEPRF ∧
      ∃ G : Garb, G.Efficient ∧ G.IsBlindGarb)
    (hNative : ∀ (P : Params) (c : ℕ), P.Valid c → P.StrongSmudge c → LWEHardFor P →
      ∀ (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ), FigCompilerValid K sC →
      ∀ H : HomEval, H.Efficient → H.Valid c →
      ∀ F : SEPRF, F.Efficient → F.IsSEPRF → ∀ G : Garb, G.Efficient → G.IsBlindGarb →
      (∀ (payload secret : Bool) (A : RestrictedDec.Adversary), A.Valid →
        HybridGap (fun lam => ppsKeyChallengeGame P K sC H F G payload secret A lam (replayKeys F lam true))
          (fun lam => ppsKeyChallengeGame P K sC H F G payload secret A lam (replayKeys F lam false))) ∧
      (∀ (payload : Bool) (A : RestrictedDec.Adversary), A.Valid →
        HybridGap (ppsHybrid34 P K sC H F G payload false A) (ppsHybrid34 P K sC H F G payload true A)) ∧
      (∀ (payload : Bool) (A : RestrictedDec.Adversary), A.Valid →
        HybridGap (fun lam => ppsHybrid56LWE P K sC H F G payload A lam true)
          (fun lam => ppsHybrid56LWE P K sC H F G payload A lam false))) :
    ∃ E : PPS, E.Efficient ∧ E.Correct ∧ E.FullyCompact ∧ E.ModeInd ∧ E.PayloadHiding ∧ E.PkUniform := by
  obtain ⟨F,hFe,hF,G,hGe,hG⟩ := hPrimitives
  obtain ⟨H,c,hHe,hH⟩ := homomorphic_evaluation
  obtain ⟨K,sC,_,hK,_⟩ := claim_4_11
  obtain ⟨P,E,hP,hPLWE,hStrong,hEff,hCorr,hCompact,hUniform,hSim⟩ :=
    construction46_finite_coin_realization_with_positive_smudging ε q χ hε hε2 hreg hLWE
      H c hHe hH K sC hK F hFe hF G hGe hG
  have strong : P.StrongSmudge c := hStrong
  obtain ⟨hSE,hGarb,hLWE⟩ := hNative P c hP strong hPLWE K sC hK H hHe hH F hFe hF G hGe hG
  obtain ⟨mode,payload⟩ := pps_construction46_security_of_hybrid_reductions P c hP strong K sC hK H hH F hF G hG
    hSE hGarb hLWE
  exact ⟨E,hEff,hCorr,hCompact,transfer_game false E _ mode (hSim false),
    transfer_game true E _ payload (hSim true),hUniform⟩
