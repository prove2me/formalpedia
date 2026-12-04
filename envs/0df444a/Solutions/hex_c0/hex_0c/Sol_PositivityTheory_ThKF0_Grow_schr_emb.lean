-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.schr_emb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T05:31:03.061929+00:00
-- url     : https://prove2.me/submissions/faca76a7-4a3b-4cb4-a050-ebde7ec88258

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_25.hex_a9.Thm_PositivityTheory_ThKF0_Grow_emb_smul
import Theorems.hex_fc.hex_d0.Thm_PositivityTheory_ThKF0_Grow_linForm_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (w : V F κ × V F κ) (f : SInf F κ) (g : (κ → Af F) → ℂ)
    (x : κ → AF F) (t : ℝ) : schr ψ (emb (t • w)) (pureA F f g) x =
      lineFn f w.1 (linForm w.2) (qc w) (fun i => evI F (x i)) t * g (fun i => (x i).2) := by
  have hEzero : evI F (0 : AF F) = 0 := map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)
  have hEadd : ∀ a b : AF F, evI F (a + b) = evI F a + evI F b := fun a b =>
    map_add (InfiniteAdeleRing.ringEquiv_mixedSpace F) a.1 b.1
  have hEmul : ∀ a b : AF F, evI F (a * b) = evI F a * evI F b := fun a b =>
    map_mul (InfiniteAdeleRing.ringEquiv_mixedSpace F) a.1 b.1
  have hEreal : ∀ t : ℝ, evI F (realAd F t) = algebraMap ℝ (mixedEmbedding.mixedSpace F) t := fun t => by
    simp [evI, realAd]
  have hsum : ∀ (s : Finset κ) (g : κ → AF F), evI F (∑ i ∈ s, g i) = ∑ i ∈ s, evI F (g i) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hEzero
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hEadd, ih]
  have hphase : ∀ (a b x : κ → AF F), At (evI F) b → ∀ t : ℝ,
      ψ (x ⬝ᵥ (realAd F t • b) + ⅟(2 : AF F) * ((realAd F t • a) ⬝ᵥ (realAd F t • b))) =
        Complex.exp (-(2 * Real.pi * Complex.I) * ((t * linForm (fun i => evI F (b i)) (fun i => evI F (x i)) +
          t ^ 2 * Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (evI F ⅟(2 : AF F) * ∑ i, evI F (a i) * evI F (b i)) : ℝ) : ℂ)) := by
    intro a b x hb t
    have hz : At (evI F) (x ⬝ᵥ (realAd F t • b) + ⅟(2 : AF F) * ((realAd F t • a) ⬝ᵥ (realAd F t • b))) := by
      intro s hs
      have hsb : ∀ i, s * b i = 0 := fun i => by simpa using congrFun (hb s hs) i
      have e1 : ∀ i, s * (x i * (realAd F t * b i)) = x i * realAd F t * (s * b i) := fun i => by ring
      have e2 : ∀ i, s * (⅟(2 : AF F) * (realAd F t * a i * (realAd F t * b i))) =
          ⅟(2 : AF F) * (realAd F t * a i * realAd F t) * (s * b i) := fun i => by ring
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, e1, e2, hsb, mul_zero, Finset.sum_const_zero,
        add_zero]
    rw [hψ.2.2 _ hz]
    congr 3
    have ev : evI F (x ⬝ᵥ (realAd F t • b) + ⅟(2 : AF F) * ((realAd F t • a) ⬝ᵥ (realAd F t • b))) =
        t • (∑ i, evI F (x i) * evI F (b i)) + (t ^ 2) • (evI F ⅟(2 : AF F) * ∑ i, evI F (a i) * evI F (b i)) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, hEadd, hEmul, hsum, hEreal, Algebra.smul_def, map_pow,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    rw [ev, map_add, map_smul, map_smul, linForm_apply]
    simp [smul_eq_mul]
  have hsnd : ∀ (z : κ → AF F), At (evI F) z → ∀ i : κ, (z i).2 = 0 := by
    intro z hz i
    let w' : AF F := LinearMap.inr F (Ainf F) (Af F) 1
    have e0 : evI F w' = 0 := map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F)
    have h : w' * z i = 0 := congrFun (hz w' e0) i
    have h2 : (1 : Af F) * (z i).2 = 0 := congrArg Prod.snd h
    simpa using h2
  have hinv : ∀ (a : mixedEmbedding.mixedSpace F), evI F (inf a) = a := fun a =>
    RingEquiv.apply_symm_apply _ _
  have hinf : ∀ (a : V F κ), At (evI F) (fun i => inf (a i)) := fun a u hu => funext fun i => by
    have h : u.1 = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (hu.trans (map_zero _).symm)
    refine Prod.ext ?_ ?_
    · change u.1 * _ = 0
      rw [h, zero_mul]
    · change u.2 * 0 = 0
      rw [mul_zero]
  have hmain : ∀ (a b : κ → AF F), At (evI F) a → At (evI F) b → ∀ t : ℝ,
      schr ψ (realAd F t • a, realAd F t • b) (pureA F f g) x =
        lineFn f (fun i => evI F (a i)) (linForm fun i => evI F (b i))
          (Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (evI F ⅟(2 : AF F) * ∑ i, evI F (a i) * evI F (b i)))
          (fun i => evI F (x i)) t * g (fun i => (x i).2) := by
    intro a b ha hb t
    have hat : At (evI F) (realAd F t • a) := fun s hs => by
      rw [smul_comm, ha s hs, smul_zero]
    have e : (fun i => evI F ((x + realAd F t • a) i)) = (fun i => evI F (x i)) + t • fun i => evI F (a i) := by
      funext i
      simp [hEadd, hEmul, hEreal, Algebra.smul_def]
    have e2 : (fun i => ((x + realAd F t • a) i).2) = fun i => (x i).2 := by
      funext i
      have h := hsnd _ hat i
      show (x i).2 + ((realAd F t • a) i).2 = (x i).2
      rw [h, add_zero]
    show ψ _ * (f (fun i => evI F ((x + realAd F t • a) i)) * g (fun i => ((x + realAd F t • a) i).2)) = _
    rw [hphase a b x hb t, e, e2, lineFn]
    exact (mul_assoc _ _ _).symm
  rw [emb_smul]
  change schr ψ (realAd F t • (fun i => inf (w.1 i)), realAd F t • (fun i => inf (w.2 i))) (pureA F f g) x = _
  rw [hmain (fun i => inf (w.1 i)) (fun i => inf (w.2 i)) (hinf w.1) (hinf w.2) t]
  simp only [hinv, qc]
