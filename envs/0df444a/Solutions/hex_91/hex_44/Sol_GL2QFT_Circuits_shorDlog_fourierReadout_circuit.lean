-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_fourierReadout_circuit
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T16:47:04.134549+00:00
-- url     : https://prove2.me/submissions/8c663554-a46b-4de8-87c3-ff0ef5462ae4

import Theorems.hex_68.hex_f4.Thm_GL2QFT_Circuits_shorDlog_singleTrial_uniform
import Theorems.hex_10.hex_1f.Thm_GL2QFT_Circuits_coherentTrials_repeatReadout
import Theorems.hex_79.hex_b1.Thm_GL2QFT_Circuits_shorDlog_productReadout_mass
import Theorems.hex_d0.hex_44.Thm_GL2QFT_Circuits_readoutProbability_stability
import Definitions.hex_80.hex_cd.Def_GL2QFT_Circuits_ShorFourierSampling
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open ShorCleanSemanticsRL ShorCleanCodesRL

open GL2QFT.Circuits.ShorSampling


theorem solution
    {P : FieldData → Prop}
    {X : FieldData → Type} [∀ D, Fintype (X D)] [∀ D, DecidableEq (X D)]
    {mX : FieldData → ℕ} (cx : ∀ D, X D → Qubits (mX D))
    (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (dlogMap : ∀ D, X D → ZMod (N D))
    (mulInv : ∀ D, ZMod (N D) → X D)
    (hInj : ∀ D, P D → Function.Injective (mulInv D))
    (hcx_inj : ∀ D, P D → Function.Injective (cx D))
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D < 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hfmX : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (mX D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hmXbnd : ∃ c : ℕ, ∀ D, P D → mX D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (M : FieldData → ℕ → ℕ)
    (hfM : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k,
      f (D.encData ++ encNat k) = encNat (M D k))
    (hMbnd : ∃ c : ℕ, ∀ D, P D → ∀ k, M D k ≤ c * (Nat.log 2 D.q + k + 2) ^ c)
    (decode : ℕ → ℕ → List (ℕ × ℕ) → ℕ)
    (hdecode : HasDecoder P N W M decode)
    (hqft : UniformlyImplementsOn P (fun D => zmodCode (W D) (N D))
      (fun D => zmodCode (W D) (N D)) (fun D => qftModMat (N D)))
    (hpow : UniformlyImplementsOn P
      (fun D => appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D))))
      (fun D => appendCode (appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))) (cx D))
      (fun D => permMat fun p : X D × (ZMod (N D) × ZMod (N D)) =>
        (p, mulInv D (p.2.1 + dlogMap D p.1 * p.2.2)))) :
    ∃ (w : FieldData→ℕ→ℕ) (c : ∀ D k,List (Instr (w D k)))
      (u : ∀ D k,EuclideanSpace ℂ (Qubits (w D k)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits (w D k)))
      (hw : ∀ D,P D→∀ k,mX D ≤ w D k ∧ W D ≤ w D k),
      (∀ D,P D→∀ k v,u D k v=act (circUnitary (c D k)) v) ∧
      (∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→∀ k,
        f (D.encData++encNat k)=encNat (w D k)++encLayer (c D k)) ∧
      (∃ a : ℕ,∀ D,P D→∀ k,(c D k).length ≤ a*(Nat.log 2 D.q+k+2)^a) ∧
      (∀ D (hD : P D) (k : ℕ) (x : X D) (answer : Qubits (W D)),
        |badMass (readOut (hw D hD k).2) answer
          (u D k (basis (padTo (w D k) (cx D x)))) -
          idealBad (M D k) (W D) (dlogMap D x) decode answer| ≤ ((1/2 : ℝ)^(k+1))^2) := by
  classical
  have hsingle := shorDlog_singleTrial_uniform cx N W dlogMap mulInv hInj hcx_inj
    hN hfN hfW hfmX hWbnd hmXbnd hqft hpow
  obtain ⟨w,c,u,hw,hu,hprint,hlen,hstate⟩ := coherentTrials_repeatReadout
    cx N W (fun D t => cx D (mulInv D t)) hcx_inj (fun D hD => (hcx_inj D hD).comp (hInj D hD))
    hN (by intro F hF; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hF
           rcases hF with rfl | rfl | rfl <;> assumption)
    (by intro F hF; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hF
        rcases hF with rfl | rfl | rfl <;> assumption)
    M hfM hMbnd decode hdecode (fun D x => trialAmp (dlogMap D x)) hsingle
  refine ⟨w,c,u,hw,hu,hprint,hlen,?_⟩
  intro D hD k x answer
  obtain ⟨pack,hpack,hclose⟩ := hstate D hD k x
  obtain ⟨hnorm,hbad⟩ := shorDlog_productReadout_mass (dlogMap D x) decode (hw D hD k).2 pack hpack
  rw [← hbad answer]
  have hactual : ‖u D k (basis (padTo (w D k) (cx D x)))‖ ≤ 1 := by
    simp [basis,ket]
  apply (readoutProbability_stability _ _ _ _ hactual hnorm.le).trans
  calc
    _ ≤ 2 * (1/2 : ℝ)^(2*k+3) := by linarith [hclose]
    _ = _ := by rw [show 2*k+3 = (k+1)*2+1 by omega, pow_succ, pow_mul]; ring
