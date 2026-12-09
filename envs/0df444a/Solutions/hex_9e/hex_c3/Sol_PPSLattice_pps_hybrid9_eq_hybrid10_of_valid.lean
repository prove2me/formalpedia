-- Prove2me | solution 1 for PPSLattice.pps_hybrid9_eq_hybrid10_of_valid
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:05:45.015476+00:00
-- url     : https://prove2.me/submissions/07f2e5c8-165a-46ce-a64e-e36afb131bba

import Definitions.hex_c5.hex_22.Def_PPSLattice_UniformKeyHybrids
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
import Definitions.hex_ea.hex_c0.Def_PPSLattice_SEPRF_IsSEPRF
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

end PPSLattice

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice

private def xorBitEquiv (n : ℕ) (mask : Str) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun f i := xor (mask.getD i.val false) (f i)
  invFun f i := xor (mask.getD i.val false) (f i)
  left_inv f := by
    funext i
    change xor (mask.getD i.val false) (xor (mask.getD i.val false) (f i)) = f i
    cases mask.getD i.val false <;> cases f i <;> rfl
  right_inv f := by
    funext i
    change xor (mask.getD i.val false) (xor (mask.getD i.val false) (f i)) = f i
    cases mask.getD i.val false <;> cases f i <;> rfl

private theorem uniform_map_equiv {α : Type} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  classical
  apply PMF.ext
  intro x
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · simp
  · intro i hi
    have hne : x ≠ e i := fun h => hi (by rw [h, e.symm_apply_apply])
    simp [hne]

private theorem xorStr_ofFn (mask : Str) (n : ℕ) (h : mask.length = n) (f : Fin n → Bool) :
    xorStr mask (List.ofFn f) = List.ofFn (xorBitEquiv n mask f) := by
  apply List.ext_getElem
  · simp [xorStr,h]
  · intro i hi hj
    have hiMask : i < mask.length := by simpa [h] using hj
    simp only [xorStr, List.getElem_zipWith, List.getElem_ofFn, xorBitEquiv, Equiv.coe_fn_mk]
    rw [List.getD_eq_getElem _ _ hiMask]

/-- XOR with any fixed mask preserves the uniform distribution on words of the same width. -/
theorem uniformDist_map_xorStr (mask : Str) (n : ℕ) (h : mask.length = n) :
    (AvgPHETH.uniformDist n).map (xorStr mask) = AvgPHETH.uniformDist n := by
  unfold AvgPHETH.uniformDist
  calc
    _ = ((PMF.uniformOfFintype (Fin n → Bool)).map (xorBitEquiv n mask)).map List.ofFn := by
      rw [PMF.map_comp, PMF.map_comp]
      congr 1
      funext f
      exact xorStr_ofFn mask n h f
    _ = _ := by rw [uniform_map_equiv]

theorem uniformDist_support_length {n : ℕ} {w : Str} (hw : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  unfold AvgPHETH.uniformDist at hw
  rw [PMF.support_map] at hw
  obtain ⟨f,_,h⟩ := hw
  rw [← h, List.length_ofFn]

/-- A fresh uniform payload remains uniform under masks that depend on a separately
sampled uniform nonce. This is the final uniform-ciphertext step in both PPS hybrids. -/
theorem uniform_nonce_mask_ciphertext (lam L : ℕ) (mask : Str → Str)
    (hMask : ∀ t : Str, t.length = lam → (mask t).length = L) :
    ((AvgPHETH.uniformDist lam).bind fun t =>
      (AvgPHETH.uniformDist L).map fun data => BeyondDS.tup [t, xorStr (mask t) data]) =
    ((AvgPHETH.uniformDist lam).bind fun t =>
      (AvgPHETH.uniformDist L).map fun data => BeyondDS.tup [t, data]) := by
  apply PMF.ext
  intro ciphertext
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro t
  by_cases ht : t ∈ (AvgPHETH.uniformDist lam).support
  · have hwidth := hMask t (uniformDist_support_length ht)
    have hdist :
        (AvgPHETH.uniformDist L).map (fun data => BeyondDS.tup [t, xorStr (mask t) data]) =
          (AvgPHETH.uniformDist L).map (fun data => BeyondDS.tup [t, data]) := by
      calc
        _ = ((AvgPHETH.uniformDist L).map (xorStr (mask t))).map
              (fun data => BeyondDS.tup [t, data]) := by simp only [PMF.map_comp, Function.comp_def]
        _ = _ := by rw [uniformDist_map_xorStr _ _ hwidth]
    rw [hdist]
  · have hz : AvgPHETH.uniformDist lam t = 0 := not_not.mp (by
      simpa only [PMF.mem_support_iff] using ht)
    simp only [hz, zero_mul]

/-- When the garbled challenge is independently uniform, the equivocated key
can use an independently uniform target output even after fixing the ciphertext. -/
theorem uniformChallengeKey_eq (F : SEPRF) (L : ℕ) (equivKey mask garbInput : Str)
    (hMask : mask.length = L) :
    ((AvgPHETH.uniformDist L).bind fun garbled =>
      (F.sim2 equivKey (xorStr mask garbled)).map fun key => BeyondDS.tup [key, garbInput]) =
    ((AvgPHETH.uniformDist L).bind fun target =>
      (F.sim2 equivKey target).map fun key => BeyondDS.tup [key, garbInput]) := by
  let rest (target : Str) := (F.sim2 equivKey target).map fun key => BeyondDS.tup [key, garbInput]
  change ((AvgPHETH.uniformDist L).bind (rest ∘ xorStr mask)) = (AvgPHETH.uniformDist L).bind rest
  rw [← PMF.bind_map, uniformDist_map_xorStr mask L hMask]

theorem key_bind_eq_on_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha,zero_mul,zero_mul]

/-- Construction 4.6 uses the secret key only in the independent nonce mask. -/
theorem construction46_skEnc_eq_garbLaw (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (crs key gk : Str) (i : ℕ) (mu : Str) :
    (construction46 P K sC H F G).skEnc lam N crs (BeyondDS.tup [key,gk]) i mu =
      (ppsGarbCipherLaw P K G lam N crs gk i mu).bind fun garbled =>
        (AvgPHETH.uniformDist lam).map fun t => BeyondDS.tup [t, xorStr (F.eval key t) garbled] := by
  simp only [construction46, ppsGarbCipherLaw, PMF.bind_bind,
    BeyondDS.untup_tup_checked, List.getD_cons_zero, List.getD_cons_succ]

/-- For a nonce-aborting oracle, two keys that agree at every allowed nonce
induce identical continuation laws. -/
theorem construction46_rejected_query_key_agree (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (crs key key' gk nonce : Str) (i : ℕ) (mu : Str)
    (hEval : ∀ t, t.length = lam → t ≠ nonce → F.eval key t = F.eval key' t)
    (continuation : Str → PMF Bool) :
    let E := construction46 P K sC H F G
    let test := fun ct => if ciphertextNonce ct = nonce then PMF.pure false else continuation ct
    ((E.skEnc lam N crs (BeyondDS.tup [key,gk]) i mu).bind test) =
      ((E.skEnc lam N crs (BeyondDS.tup [key',gk]) i mu).bind test) := by
  dsimp only
  simp only [construction46_skEnc_eq_garbLaw, PMF.bind_bind, PMF.bind_map]
  congr 1
  funext garbled
  apply key_bind_eq_on_support
  intro t ht
  simp only [Function.comp_apply, ciphertextNonce, BeyondDS.untup_tup_checked, List.getD_cons_zero]
  by_cases h : t = nonce
  · simp only [if_pos h]
  · simp only [if_neg h, hEval t (uniformDist_support_length ht) h]

/-- The same final key sampler can follow either query key, provided the query
keys agree away from the challenge nonce. -/
theorem runMiddleHybrid_query_keys_agree (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (lam N : ℕ) (crs key key' gk : Str)
    (istar : ℕ) (payload : Bool) (nonce : Str) (keyLaw : Finset ℕ → PMF Str)
    (hEval : ∀ t, t.length = lam → t ≠ nonce → F.eval key t = F.eval key' t) :
    ∀ (fuel : ℕ) (state input : Str),
      runMiddleHybrid (construction46 P K sC H F G) A lam N crs (BeyondDS.tup [key,gk])
        istar payload nonce keyLaw fuel state input =
      runMiddleHybrid (construction46 P K sC H F G) A lam N crs (BeyondDS.tup [key',gk])
        istar payload nonce keyLaw fuel state input := by
  intro fuel
  induction fuel with
  | zero =>
    intro state input
    rfl
  | succ fuel ih =>
    intro state input
    let E := construction46 P K sC H F G
    let go (queryKey : Str) (s feedback : Str) :=
      runMiddleHybrid E A lam N crs (BeyondDS.tup [queryKey,gk]) istar payload nonce
        keyLaw fuel s feedback
    unfold runMiddleHybrid
    rw [ppsRunAbortQuery,ppsRunAbortQuery]
    congr 1
    funext r
    cases decPMove r.2 with
    | guess b => rfl
    | setS S => rfl
    | query i mu =>
      by_cases hQuery : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos hQuery, decide_eq_true_eq]
        change (E.skEnc lam N crs (BeyondDS.tup [key,gk]) i mu).bind
            (fun ct => if ciphertextNonce ct = nonce then PMF.pure false else go key r.1 ct) =
          (E.skEnc lam N crs (BeyondDS.tup [key',gk]) i mu).bind
            (fun ct => if ciphertextNonce ct = nonce then PMF.pure false else go key' r.1 ct)
        rw [construction46_rejected_query_key_agree P K sC H F G lam N crs key key' gk nonce
          i mu hEval (go key r.1)]
        congr 1
        funext ct
        by_cases hCut : ciphertextNonce ct = nonce
        · simp only [if_pos hCut]
        · simp only [if_neg hCut]
          exact ih r.1 ct
      · simp only [if_neg hQuery]
        exact ih r.1 []

/-- An independent key draw used only at the final set selection can be made
before any adaptive queries, leaving the entire run distribution unchanged. -/
theorem runMiddleHybrid_key_bind (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (nonce : Str)
    (keys : PMF Str) (family : Str → Finset ℕ → PMF Str) :
    ∀ (fuel : ℕ) (state input : Str),
      runMiddleHybrid E A lam N crs msk istar payload nonce
          (fun S => keys.bind fun k => family k S) fuel state input =
        keys.bind fun k => runMiddleHybrid E A lam N crs msk istar payload nonce
          (family k) fuel state input := by
  intro fuel
  induction fuel with
  | zero =>
    intro state input
    simp only [runMiddleHybrid, ppsRunAbortQuery, PMF.bind_const]
  | succ fuel ih =>
    intro state input
    unfold runMiddleHybrid
    simp only [ppsRunAbortQuery]
    rw [PMF.bind_comm keys (A.activate lam state input)]
    congr 1
    funext r
    cases decPMove r.2 with
    | guess b => simp only [PMF.bind_const]
    | setS S =>
      by_cases hSet : S ⊆ Finset.Icc 1 N ∧
          ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos hSet, PMF.bind_bind]
      · simp only [if_neg hSet, PMF.bind_const]
    | query i mu =>
      by_cases hQuery : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos hQuery]
        rw [PMF.bind_comm keys (E.skEnc lam N crs msk i mu)]
        congr 1
        funext ct
        by_cases hCut : decide (ciphertextNonce ct = nonce) = true
        · simp only [if_pos hCut, PMF.bind_const]
        · simp only [if_neg hCut]
          exact ih r.1 ct
      · simp only [if_neg hQuery]
        exact ih r.1 []

private theorem equivocation_agrees_of_uniform_support (F : SEPRF) (hF : F.IsSEPRF)
    {lam L : ℕ} (hl : 1 ≤ lam) (hL : 1 ≤ L) (nonce : Str) (hNonce : nonce.length = lam)
    (eqKey : Str) (hEq : eqKey ∈ (F.sim1 lam L nonce).support) (key : Str)
    (hKey : key ∈ ((AvgPHETH.uniformDist L).bind (F.sim2 eqKey)).support)
    (t : Str) (ht : t.length = lam) (hne : t ≠ nonce) :
    F.eval eqKey t = F.eval key t := by
  obtain ⟨target,hTarget,hSupp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hKey
  exact ((hF.2.1 lam L hl hL nonce hNonce target (uniformDist_support_length hTarget)
    eqKey hEq key hSupp).1 t ht hne).symm

/-- The two exact conditional continuations agree. The challenge is already
fixed in the adversary's input, so this comparison permits arbitrary earlier
history and every valid SEPRF setup outcome. -/
theorem ppsHybrid9Run_eq_hybrid10Run (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (lam N istar : ℕ) (crs gk eqKey nonce mask : Str)
    (hLam : 1 ≤ lam) (hL : 1 ≤ c46L P sC G lam N)
    (hNonce : nonce.length = lam) (hMask : mask.length = c46L P sC G lam N)
    (hEq : eqKey ∈ (F.sim1 lam (c46L P sC G lam N) nonce).support)
    (payload : Bool) (garbedInput : Finset ℕ → Str) (fuel : ℕ) (state input : Str) :
    ppsHybrid9Run P K sC H F G A lam N istar crs gk eqKey nonce mask payload garbedInput fuel state input =
    ppsHybrid10Run P K sC H F G A lam N istar crs gk eqKey nonce payload garbedInput fuel state input := by
  unfold ppsHybrid9Run ppsHybrid10Run
  dsimp only
  simp only [uniformChallengeKey_eq F (c46L P sC G lam N) eqKey mask _ hMask]
  let keys := (AvgPHETH.uniformDist (c46L P sC G lam N)).bind (F.sim2 eqKey)
  let family (key : Str) (S : Finset ℕ) := PMF.pure (BeyondDS.tup [key,garbedInput S])
  have hFamily (S : Finset ℕ) :
      ((AvgPHETH.uniformDist (c46L P sC G lam N)).bind fun target =>
        (F.sim2 eqKey target).map fun key => BeyondDS.tup [key,garbedInput S]) =
          keys.bind fun key => family key S := by
    rw [show keys = (AvgPHETH.uniformDist (c46L P sC G lam N)).bind (F.sim2 eqKey) by rfl,
      PMF.bind_bind]
    congr 1
  simp only [hFamily,runMiddleHybrid_key_bind]
  apply key_bind_eq_on_support
  intro key hKey
  exact runMiddleHybrid_query_keys_agree P K sC H F G A lam N crs eqKey key gk
    istar payload nonce (family key)
    (equivocation_agrees_of_uniform_support F hF hLam hL nonce hNonce eqKey hEq key hKey)
    fuel state input

/-- Lemma 4.23 and the corresponding payload transition, for the full games.
This uses SEPRF correctness and a positive garbled challenge width. -/
theorem pps_hybrid9_eq_hybrid10 (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (hLam : 1 ≤ lam)
    (hL : ∀ N ≥ 1, 1 ≤ c46L P sC G lam N) :
    ppsHybrid910 P K sC H F G payload false A lam =
      ppsHybrid910 P K sC H F G payload true A lam := by
  unfold ppsHybrid910
  congr 1
  funext initial
  dsimp only
  by_cases hInit : decBin ((BeyondDS.untup initial.2).getD 1 []) ∈
      Finset.Icc 1 (decBin ((BeyondDS.untup initial.2).getD 0 [])) ∧
      (payload = true → ((BeyondDS.untup initial.2).getD 2 []).length = lam)
  · simp only [if_pos hInit, if_true, Bool.false_eq_true, if_false]
    have hN := (Finset.mem_Icc.mp hInit.1).1.trans (Finset.mem_Icc.mp hInit.1).2
    apply key_bind_eq_on_support
    intro nonce hNonce
    congr 1
    funext crs
    congr 1
    funext gk
    apply key_bind_eq_on_support
    intro eqKey hEq
    apply key_bind_eq_on_support
    intro mask hMask
    exact ppsHybrid9Run_eq_hybrid10Run P K sC H F hF G A lam _ _ crs gk eqKey nonce mask
      hLam (hL _ hN) (uniformDist_support_length hNonce) (uniformDist_support_length hMask)
      hEq payload _ _ _ _
  · simp only [if_neg hInit]

/-- Positive input and output widths force positive garbling width. Two
zero-gate circuits differing in a projection cannot both garble to []. -/
theorem blindGarb_glen_pos (G : Garb) (hG : G.IsBlindGarb)
    {lam s ell lo : ℕ} (hl : 1 ≤ lam) (hs : 1 ≤ s) (he : 1 ≤ ell) (ho : 1 ≤ lo) :
    1 ≤ G.glen lam s ell lo := by
  obtain ⟨gk,hk⟩ := (G.setup lam s ell).support_nonempty
  let cTrue : RestrictedDec.Circuit := ⟨[],List.replicate lo 0⟩
  let cFalse : RestrictedDec.Circuit := ⟨[],List.replicate lo ell⟩
  let x : Str := List.replicate ell true
  have hx : x.length = ell := List.length_replicate
  have hCT : circSize cTrue ≤ s := Nat.zero_le _
  have hCF : circSize cFalse ≤ s := Nat.zero_le _
  obtain ⟨t,ht⟩ := (G.circGarb gk cTrue).support_nonempty
  obtain ⟨f,hf⟩ := (G.circGarb gk cFalse).support_nonempty
  have hLT := hG.1 lam s ell hl hs he gk hk cTrue hCT t ht
  have hLF := hG.1 lam s ell hl hs he gk hk cFalse hCF f hf
  have hET := hG.2.1 lam s ell hl hs he gk hk cTrue hCT x hx t ht
  have hEF := hG.2.1 lam s ell hl hs he gk hk cFalse hCF x hx f hf
  have hFirst : (List.replicate ell true).getD 0 false = true :=
    List.getD_replicate true (by omega : 0 < ell)
  have hTrue : cTrue.eval x = List.replicate lo true := by
    simp only [cTrue, x, RestrictedDec.Circuit.eval, List.foldl_nil,List.map_replicate,hFirst]
  have hFalse : cFalse.eval x = List.replicate lo false := by
    simp [cFalse, x, RestrictedDec.Circuit.eval]
  by_contra! hz
  have hz' : G.glen lam s ell lo = 0 := by omega
  have ht' : t = [] := List.length_eq_zero_iff.mp (by simpa [cTrue,hz'] using hLT)
  have hf' : f = [] := List.length_eq_zero_iff.mp (by simpa [cFalse,hz'] using hLF)
  rw [ht', hTrue] at hET
  rw [hf', hFalse] at hEF
  have : (List.replicate lo true).headD false = (List.replicate lo false).headD false :=
    congrArg (fun a : Str => a.headD false) (hET.symm.trans hEF)
  cases lo with
  | zero => omega
  | succ n => simp [List.replicate_succ] at this

/-- A correct Figure 1 compiler allocates at least one gate at positive
security parameter: with all-zero inputs a chosen payload can require true. -/
theorem figCompilerValid_size_pos (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (lam N n q : ℕ) (hl : 1 ≤ lam) (hN : 1 ≤ N) (hq : q.Prime) :
    1 ≤ sC lam N n q := by
  let m := n * Nat.clog 2 q
  let a := Nat.clog 2 N * m
  let ell := n * m * Nat.clog 2 q
  let A : Matrix (Fin n) (Fin a) (ZMod q) := 0
  let s : Fin n → ZMod q := 0
  let e : Fin a → ZMod q := 0
  let P : Matrix (Fin n) (Fin lam) (ZMod q) := 0
  let et : Fin lam → ZMod q := 0
  let tg : Fin lam → ZMod q := 0
  let mu : Str := List.replicate lam true
  let r : List ℕ := List.replicate (a+n*lam+lam) 0
  let x : Str := List.replicate ell false
  have hp : 0 < 2 ^ (Nat.clog 2 q + lam) / q := by
    apply Nat.div_pos _ hq.pos
    exact (Nat.le_pow_clog (by decide) q).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hr : ∀ v ∈ r, v < 2 ^ (Nat.clog 2 q + lam) / q := by
    intro v hv
    have he := List.eq_of_mem_replicate hv
    simpa only [he] using hp
  have hi : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl,hN⟩
  obtain ⟨hSize,hEval⟩ := hK.2.2 lam N n q hq A s e P et tg 1 mu r hi
    (by simp [mu]) (by simp [r,a,m]) hr
  have hE := hEval x (by simp [x,ell,m])
  let C := K (figCode lam N n q A s e P et tg 1 mu r)
  change C.eval x = _ at hE
  have hTail : true ∈ figOut q n m N lam A s e P et tg 1 mu r x := by
    rw [figOut_eq_pre_append_dynamic, List.mem_append]
    right
    unfold figDynamicOut
    rw [List.mem_append]
    right
    rw [List.mem_ofFn]
    refine ⟨⟨0,by omega⟩, ?_⟩
    have hDiv : q / (2*q) = 0 := Nat.div_eq_of_lt (by have := hq.pos; omega)
    unfold round2
    simp [tg, mu, Nat.zero_lt_of_lt hl,hDiv]
  by_contra! hZ
  have hEmpty : C.gates = [] := List.length_eq_zero_iff.mp (by
    change C.gates.length ≤ sC lam N n q at hSize
    omega)
  rw [← hE, RestrictedDec.Circuit.eval, hEmpty] at hTail
  simp [x] at hTail

/-- The challenge width used by the SEPRF reductions is positive for every
admissible population under the exact compiler and garbling interfaces. -/
theorem construction46_garbled_width_pos (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (G : Garb) (hG : G.IsBlindGarb) (lam N : ℕ) (hl : 1 ≤ lam) (hN : 1 ≤ N) :
    1 ≤ c46L P sC G lam N := by
  obtain ⟨hQ,hNum,_⟩ := hP.1 lam N hN
  have hLog : 0 < Nat.clog 2 (P.q lam N) := Nat.clog_pos (by decide) hQ.one_lt
  have hM : 0 < P.m lam N := Nat.mul_pos (by omega) hLog
  have hEll : 1 ≤ c46InLen P lam N := by
    unfold c46InLen
    have h := Nat.mul_pos (Nat.mul_pos (by omega : 0 < P.n lam N) hM) hLog
    omega
  have hOut : 1 ≤ c46OutLen P lam N := by unfold c46OutLen; omega
  unfold c46L
  exact blindGarb_glen_pos G hG hl
    (figCompilerValid_size_pos K sC hK lam N (P.n lam N) (P.q lam N) hl hN hQ)
    hEll hOut

/-- On a positive security parameter, Hybrids 9 and 10 have identical laws
under the published parameter, compiler, garbling and equivocation hypotheses. -/
theorem _root_.solution
    (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (hLam : 1 ≤ lam) :
    ppsHybrid910 P K sC H F G payload false A lam =
      ppsHybrid910 P K sC H F G payload true A lam := by
  apply pps_hybrid9_eq_hybrid10 P K sC H F hF G payload A lam hLam
  intro N hN
  exact construction46_garbled_width_pos P c hP K sC hK G hG lam N hLam hN

end PPSLattice

#print axioms solution
