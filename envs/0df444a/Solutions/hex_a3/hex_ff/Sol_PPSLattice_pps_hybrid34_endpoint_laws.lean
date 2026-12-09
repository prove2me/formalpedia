-- Prove2me | solution 1 for PPSLattice.pps_hybrid34_endpoint_laws
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T00:50:51.227946+00:00
-- url     : https://prove2.me/submissions/ddb9b5e6-e09f-47f3-a694-1444d507b413

import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_ae.hex_34.Def_PPSLattice_FigCompilerValid

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

theorem key_bind_eq_on_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha,zero_mul,zero_mul]

theorem uniformDist_support_length {n : ℕ} {w : Str} (hw : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  unfold AvgPHETH.uniformDist at hw
  rw [PMF.support_map] at hw
  obtain ⟨f,_,h⟩ := hw
  rw [← h, List.length_ofFn]

private theorem ppsChallengeCircuits_real (P : Params) (K : Str → RestrictedDec.Circuit) (G : Garb)
    (lam N istar : ℕ) (crs gk : Str) (muLaw : PMF Str) :
    (ppsChallengeCircuits P K lam N istar crs muLaw).bind (G.circGarb gk) =
      muLaw.bind (ppsGarbCipherLaw P K G lam N crs gk istar) := by
  simp only [ppsChallengeCircuits,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rfl

private theorem ppsChallenge_input_length (P : Params) (H : HomEval) (lam N : ℕ)
    (crs : Str) (S : Finset ℕ) : (ppsChallengeInput P H lam N crs S).length = c46InLen P lam N := by
  simp [ppsChallengeInput,c46InLen,encMat,encVec,List.length_flatten,List.map_ofFn,
    Function.comp_def,AvoidPlast.fixedBits,Nat.mul_assoc]

private theorem challengeCoins_member {α : Type} (p : PMF α) (n : ℕ) (x : Fin n → α)
    (hx : x ∈ (iidVec p n).support) (i : Fin n) : x i ∈ p.support := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [iidVec,PMF.mem_support_bind_iff] at hx
    obtain ⟨a,ha,hm⟩ := hx
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using ha
    · simpa only [Fin.cons_succ] using ih t ht j

private theorem ppsChallengeCircuits_sim (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (G : Garb) (payload : Bool) (lam N istar : ℕ) (hi : istar ∈ Finset.Icc 1 N)
    (crs gk muA : Str) (hMu : payload = true → muA.length = lam) (S : Finset ℕ) :
    let x := ppsChallengeInput P H lam N crs S
    let mu := if payload then PMF.pure muA else AvgPHETH.uniformDist lam
    ((ppsChallengeCircuits P K lam N istar crs mu).bind fun C => G.sim gk x (C.eval x)) =
      (ppsFigureHybridRaw P H payload false lam N istar crs muA S).bind (G.sim gk x) := by
  dsimp only
  have hN := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  obtain ⟨hq,_,_⟩ := hP.1 lam N hN
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let t := Nat.clog 2 N*m
  let A := decMat q n t crs
  let count := t+n*lam+lam
  let b := 2^(Nat.clog 2 q+lam)/q
  have hb : 0 < b := Nat.div_pos ((Nat.le_pow_clog (by decide) q).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) hq.pos
  unfold ppsChallengeCircuits ppsFigureHybridRaw ppsFigureHybridRawWithNoise
  simp only [Bool.and_false,Bool.false_eq_true,if_false,PMF.bind_bind,PMF.pure_bind,
    PMF.bind_map,Function.comp_def]
  apply key_bind_eq_on_support
  intro mu hmu
  have hLen : mu.length = lam := by
    cases payload
    · exact uniformDist_support_length hmu
    · have he : mu = muA := (PMF.mem_support_pure_iff _ _).mp hmu
      rw [he,hMu rfl]
  apply congrArg (PMF.bind (iidVec (uniformZq q) n))
  funext s
  apply congrArg (PMF.bind (iidVec (dGaussZq q (P.chi lam N)) t))
  funext e
  apply congrArg (PMF.bind (uniformMat q n lam))
  funext Pm
  rw [PMF.bind_comm (iidVec (tgLaw q (P.B lam N)) lam)
    (iidVec ((unifInt ⌊Real.sqrt m * P.chit lam N⌋₊).map (fun z : ℤ => (z : ZMod q))) lam)]
  apply congrArg (PMF.bind (iidVec ((unifInt ⌊Real.sqrt m * P.chit lam N⌋₊).map (fun z : ℤ => (z : ZMod q))) lam))
  funext et
  apply congrArg (PMF.bind (iidVec (tgLaw q (P.B lam N)) lam))
  funext tg
  apply key_bind_eq_on_support
  intro coins hcoins
  have hcoins' : ∀ y ∈ (List.ofFn coins), y < b := by
    intro y hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    have hj := challengeCoins_member _ count coins hcoins j
    change coins j ∈ (MinSumClust.unifOr (Finset.range b) 0).support at hj
    have hRange : (Finset.range b).Nonempty := ⟨0,Finset.mem_range.mpr hb⟩
    rw [MinSumClust.unifOr,dif_pos hRange,PMF.support_uniformOfFinset] at hj
    exact Finset.mem_range.mp hj
  have eq := (hK.2.2 lam N n q hq A s e Pm et tg istar mu (List.ofFn coins)
    hi hLen List.length_ofFn hcoins').2 (ppsChallengeInput P H lam N crs S)
    (ppsChallenge_input_length P H lam N crs S)
  exact congrArg (G.sim gk (ppsChallengeInput P H lam N crs S)) eq

/-- Both complete adaptive worlds are the exact hybrids at the endpoints of
one well-formed garbling challenge with the shared Figure 1 circuit law. -/
theorem _root_.solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (G : Garb) (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) :
    ppsHybrid34 P K sC H F G payload false A lam = ppsHybrid23 P K sC H F G payload true A lam ∧
    ppsHybrid34 P K sC H F G payload true A lam = ppsHybrid45 P K sC H F G payload false A lam := by
  constructor
  · unfold ppsHybrid34 ppsHybrid23
    congr 1
    funext r
    dsimp only
    by_cases hr : decBin ((BeyondDS.untup r.2).getD 1 []) ∈
        Finset.Icc 1 (decBin ((BeyondDS.untup r.2).getD 0 [])) ∧
        (payload = true → ((BeyondDS.untup r.2).getD 2 []).length = lam)
    · simp only [if_pos hr,Bool.false_eq_true,if_false,if_true]
      congr 1
      funext nonce
      congr 1
      funext crs
      congr 1
      funext gk
      congr 1
      funext eqKey
      unfold ppsHybrid3Run
      congr 1
      funext mask
      unfold ppsChallengeInput
      simp only [← PMF.bind_bind,ppsChallengeCircuits_real]
    · simp only [if_neg hr]
  · unfold ppsHybrid34 ppsHybrid45 ppsMiddleHybrid
    congr 1
    funext r
    dsimp only
    by_cases hr : decBin ((BeyondDS.untup r.2).getD 1 []) ∈
        Finset.Icc 1 (decBin ((BeyondDS.untup r.2).getD 0 [])) ∧
        (payload = true → ((BeyondDS.untup r.2).getD 2 []).length = lam)
    · simp only [if_pos hr,if_true]
      congr 1
      funext nonce
      congr 1
      funext crs
      congr 1
      funext gk
      congr 1
      funext eqKey
      congr 1
      funext mask
      congr 1
      funext S
      unfold middleKeyLaw
      simp only [← PMF.bind_bind]
      rw [ppsChallengeCircuits_sim P c hP K sC hK H G payload lam _ _ hr.1 crs gk _ hr.2 S]
      rfl
    · simp only [if_neg hr]

end PPSLattice

#print axioms solution
