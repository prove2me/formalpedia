-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SplitClassesAll.tbWFull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:53:30.151061+00:00
-- url     : https://prove2.me/submissions/480d5374-3e66-42bc-9092-a428be6dd55f

import Definitions.hex_3f.hex_86.Def_Formalism_WachLatticeTwists_SplitClassesAll_HZeroFromWFull
import Definitions.hex_59.hex_c5.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_H0WeightInvariants
import Definitions.hex_62.hex_08.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_HZeroFromWFull
import Theorems.hex_03.hex_1a.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_class_of_w_zero_in_H1
import Theorems.hex_8b.hex_ef.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_kerExp
import Theorems.hex_9e.hex_a2.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_pieceWThm
import Theorems.hex_bd.hex_43.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_recip
import Theorems.hex_3f.hex_79.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_w_facts
import Theorems.hex_7a.hex_4d.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_genM
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology Formalism.RepresentationBoundsCohomology.JT Polynomial
namespace Formalism.RepresentationBoundsCohomology.SplitClassesAll
theorem _root_.solution : StatTBWFull := by
  intro ℓ _ R r L En M0 h0 W U A Y' F hX hA hY1 hY2 hHT e d D X infm infX K T φ ψ hd hin hLES hT5 hCR
    hK hTI hT4 hT3 htf Gs _ _ _ M _ _ _ _ _ _ MB _ _ _ _ _ aM aB Fj Hs γs lg ε iGe iB Os _ _ cupL embB
    hlg hadd hH hgen hγ hsq hcup hpin hLa hRV _ _ _ _ exQ Hfs δ hexQ hcompat hspan hdim hLu hcorF hcr
    hC hL hdR hH2
  obtain ⟨hv, hm1, hm2, _⟩ := w_facts R F
  obtain ⟨_, _, _, hsm⟩ := genM ℓ (R.χ R.γ) R.s (M0 + h0) F.s1 F.s2 F.valγ
  have hRec : D.Recip (beta ℓ R.s e) := recip ℓ D R.s e Os cupL F.s1 htf hLa hRV

  have hlog : ∀ x, ((ℓ : ℤ_[ℓ]) ^ (R.s + ceilE ℓ e)) • D.bW (D.gE (T.infm x)) ∈ D.La0 := by
    intro x
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := hpin x
    obtain ⟨y', ⟨y, rfl⟩, c'', hc'', heq⟩ := class_of_w_zero_in_H1 ℓ Gs M MB aM aB Fj Hs γs lg ε R.s (ceilE ℓ e)
      (LinearMap.range embB) c hlg hadd hH hgen hγ hc2 hc3 hc4
    obtain ⟨c', hc', hcl⟩ := hcup y
    have : c' = c'' := by
      apply Subtype.ext
      funext σ
      rw [hc', hc'']
    rw [hLa]
    refine ⟨y, ?_⟩
    apply iB.injective
    rw [hcl, this, ← heq, hc1, map_smul, hsq]

  have hCor : D.Cor d := by
    refine ⟨hcr, fun z hz => hcorF z ?_⟩
    set k : ℕ := (-(beta ℓ R.s e)).toNat with hk
    set n : ℕ := ((k : ℤ) + beta ℓ R.s e).toNat with hn
    have hn' : (n : ℤ) = k + beta ℓ R.s e := by
      rw [hn, Int.toNat_of_nonneg]
      have := Int.self_le_toNat (-(beta ℓ R.s e))
      omega
    have hℓ0 : ((ℓ : ℚ_[ℓ]) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
    refine kerExp ℚ_[ℓ] D.HV D.HB exQ Hfs δ (D.La0 : Set D.HB) ((ℓ : ℚ_[ℓ]) ^ n) hℓ0 hspan ?_ hdim hLu z
      (by rw [hexQ, hz])
    intro y hy
    obtain ⟨z', hz'⟩ := hRec y k n (D.La0.smul_mem _ hy) hn'
    refine ⟨D.jW z', ?_⟩
    rw [hexQ, ← hz', ← hcompat]
    push_cast
    rfl
  exact ⟨F.s1, F.s2, hsm, F.valγ, hv, hd,
    (X.toLL fun k => pieceW R L W (A.map R.ϑ) Y' (0 + k) (infm k) (infX k)), K, T, φ, ψ,
    (fun k => pieceWThm ℓ R r L En M0 h0 W U A Y' F hX hA hY1 hY2 hHT (0 + k) (infm k) (infX k)
      (hin k).2.1 (hin k).2.2), hLES, hT5, hCR, hK, hTI, hT4, hT3, htf, hlog, hC, hL, hdR, hH2, hRec, hCor⟩
end Formalism.RepresentationBoundsCohomology.SplitClassesAll
