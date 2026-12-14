-- Prove2me | solution 1 for FasterRandDD.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-14T16:37:55.126439+00:00
-- url     : https://prove2.me/submissions/17f933c9-e4ce-4487-b577-3cc80df7bb48

import Mathlib
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_42.hex_c8.Def_FasterRandDD_Pauli
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD
import Definitions.hex_4e.hex_43.Def_FasterRandDD_Protocols

open Matrix
open scoped Kronecker
open FasterRandDD

open scoped Matrix.Norms.L2Operator
open NormedSpace Filter Asymptotics
open scoped Topology
noncomputable section
namespace Uhrig
abbrev P := ℂ × ℂ
def rot (z : ℂ) (v : P) : P := (z*v.1,z⁻¹*v.2)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ
omit [DecidableEq ι] in
lemma noRes {N n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (2*N))
    (hm : z^N = -1) (hn : n < N) (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => P) A)
    (h : ∀ v, p (fun _ => rot z v) = -p (fun _ => v)) (v : P) :
    p (fun _ => v) = 0 := by
  let a : P := (v.1,0)
  let b : P := (0,v.2)
  let F := fun j : ℕ => p (fun _ => (z^j • a + (z⁻¹)^j • b))
  have recF (j : ℕ) : F j = (-1:ℂ)^j • p (fun _ => v) := by
    induction j with
    | zero => simp [F,show a+b=v by ext <;> simp [a,b]]
    | succ j ih =>
      have e : z^(j+1) • a + (z⁻¹)^(j+1) • b = rot z (z^j • a + (z⁻¹)^j • b) := by
        ext <;> simp [rot,a,b,pow_succ] <;> ring
      unfold F at *
      rw [e,h,ih,pow_succ',mul_smul,neg_one_smul]
  let m := 2*N
  have total : ∑ j ∈ Finset.range m, (-1:ℂ)^j • F j = 0 := by
    unfold F
    simp_rw [show ∀ j : ℕ, (fun _ : Fin n => z^j • a + (z⁻¹)^j • b) =
      (fun _ => z^j • a) + (fun _ => (z⁻¹)^j • b) from fun _ => rfl,
      p.map_add_univ,Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    let w := s.piecewise (fun _ => a) (fun _ => b)
    let r := fun i => if i ∈ s then z else z⁻¹
    have e (j : ℕ) : s.piecewise (fun _ => z^j • a) (fun _ => (z⁻¹)^j • b) =
        (fun i => r i ^ j • w i) := by
      funext i
      by_cases hi : i ∈ s <;> simp [w,r,hi]
    let u := (-1:ℂ) * ∏ i, r i
    have ue : u = z^(N-n+2*s.card) := by
      have zn := hz.ne_zero (by omega)
      have re (i) : r i = z⁻¹ * (if i ∈ s then z^2 else 1) := by
        unfold r
        split <;> field_simp
      unfold u
      simp only [re,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        ← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      rw [pow_add, pow_mul,← hm,← mul_assoc,inv_pow,← pow_sub₀ _ zn hn.le]
    have hu : u ≠ 1 := by
      rw [ue]
      have sc : s.card ≤ n := by simpa using Finset.card_le_univ s
      exact hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have um : u^m = 1 := by rw [ue,← pow_mul,mul_comm,pow_mul,show z^m=1 from hz.pow_eq_one,one_pow]
    have su : ∑ j ∈ Finset.range m, u^j = 0 := by rw [geom_sum_eq hu,um,sub_self,zero_div]
    simp_rw [e,p.map_smul_univ,Finset.prod_pow,← mul_smul,← mul_pow] 
    rw [← Finset.sum_smul,show ∑ j ∈ Finset.range m, ((-1:ℂ) * ∏ i, r i)^j = 0 from su,zero_smul]
  simp_rw [recF,← mul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] at total
  rw [Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,smul_eq_zero] at total
  exact total.resolve_left (by unfold m; exact_mod_cast (show 2*N ≠ 0 by omega))

omit [DecidableEq ι] in
lemma sphere {N n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (2*N))
    (hn : n < N) (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => P) A)
    (h : ∀ v, p (fun _ => rot z (rot z v)) = p (fun _ => v))
    (v : P) :
    p (fun _ => (v.2,v.1)) = p (fun _ => v) := by
  let a : P := (1,0)
  let b : P := (0,1)
  let w := fun s : Finset (Fin n) => s.piecewise (fun _ => a) (fun _ => b)
  let R := fun (j : ℕ) (x : P) => ((z^2)^j*x.1,((z^2)⁻¹)^j*x.2)
  have recF (x : P) (j : ℕ) : p (fun _ => R j x) = p (fun _ => x) := by
    induction j with
    | zero => simp [R]
    | succ j ih =>
      have e : R (j+1) x = rot z (rot z (R j x)) := by
        ext <;> simp [rot,R,pow_succ] <;> ring
      rw [e,h,ih]
  let r := fun (s : Finset (Fin n)) (i : Fin n) => if i ∈ s then z^2 else (z^2)⁻¹
  let u := fun s => ∏ i, r s i
  let c := fun (s : Finset (Fin n)) (x : P) => x.1^s.card * x.2^(n-s.card)
  have expansion (x : P) : (N:ℂ) • p (fun _ => x) =
      ∑ s : Finset (Fin n), ((∑ j ∈ Finset.range N, u s^j) * c s x) • p (w s) := by
    have e (j) : R j x = ((z^2)^j*x.1) • a + (((z^2)⁻¹)^j*x.2) • b := by ext <;> simp [R,a,b]
    have all (j) : p (fun _ => x) = ∑ s, (u s^j * c s x) • p (w s) := by
      rw [← recF x j,e]
      rw [show (fun _ : Fin n => ((z^2)^j*x.1) • a + (((z^2)⁻¹)^j*x.2) • b) =
        (fun _ => ((z^2)^j*x.1) • a) + (fun _ => (((z^2)⁻¹)^j*x.2) • b) from rfl,p.map_add_univ]
      apply Finset.sum_congr rfl
      intro s _
      let d := fun i => if i ∈ s then x.1 else x.2
      have t : ∏ i, d i = c s x := by
        unfold d c
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ s)]
        simp [Finset.filter_not]
        congr 1
        · rw [Finset.prod_congr rfl (g := fun _ => x.1) (fun i hi => if_pos hi),Finset.prod_const]
        · rw [Finset.prod_congr rfl (g := fun _ => x.2) (fun i hi => if_neg (Finset.mem_sdiff.mp hi).2),
            Finset.prod_const,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
      rw [show s.piecewise (fun _ => ((z^2)^j*x.1) • a) (fun _ => (((z^2)⁻¹)^j*x.2) • b) =
          (fun i => (r s i ^ j * d i) • w s i) by
            funext i; by_cases hi : i ∈ s <;> simp [r,w,d,hi],
        p.map_smul_univ,Finset.prod_mul_distrib,Finset.prod_pow,t]
    simp_rw [Finset.sum_mul,Finset.sum_smul]
    rw [Finset.sum_comm]
    simp_rw [← all,Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]
  have zn := hz.ne_zero (by omega)
  have he (s : Finset (Fin n)) : u s * (z^2)^n = (z^2)^(2*s.card) := by
    have re (i) : r s i = (z^2)⁻¹ * (if i ∈ s then (z^2)^2 else 1) := by
      unfold r
      split <;> field_simp
    unfold u
    simp only [re,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rw [pow_mul (z^2) 2,inv_pow]
    field_simp
  have q : (N:ℂ) • p (fun _ => (v.2,v.1)) = (N:ℂ) • p (fun _ => v) := by
    rw [expansion,expansion]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hu : u s = 1
    · have e := he s
      rw [hu,one_mul,← pow_mul,← pow_mul] at e
      have sc : s.card ≤ n := by simpa using Finset.card_le_univ s
      have hh : n = 2*s.card := by
        have a : (z^2)^N = 1 := by rw [← pow_mul,hz.pow_eq_one]
        by_cases lt : 2*s.card < N
        · have := hz.pow_inj (by omega : 2*n < 2*N) (by omega : 2*(2*s.card) < 2*N) e
          omega
        · have t : (z^2)^n = (z^2)^(2*s.card-N) := by
            rw [pow_sub₀ _ (pow_ne_zero 2 zn) (by omega),a,inv_one,mul_one,← pow_mul,← pow_mul]; exact e
          rw [← pow_mul,← pow_mul] at t
          have := hz.pow_inj (by omega : 2*n < 2*N) (by omega : 2*(2*s.card-N) < 2*N) t
          omega
      simp only [c,show n-s.card=s.card by omega,mul_comm (v.2^s.card)]
    · have um : u s^N = 1 := by
        have a : (z^2)^N = 1 := by rw [← pow_mul,hz.pow_eq_one]
        have t := congrArg (fun x : ℂ => x^N) (he s)
        have e (k : ℕ) : ((z^2)^k)^N = 1 := by rw [← pow_mul,mul_comm,pow_mul,a,one_pow]
        change (u s * (z^2)^n)^N = ((z^2)^(2*s.card))^N at t
        rw [mul_pow,e,e,mul_one] at t
        exact t
      rw [geom_sum_eq hu,um,sub_self,zero_div,zero_mul,zero_mul]
  exact smul_right_injective A (by exact_mod_cast (show N ≠ 0 by omega) : (N:ℂ) ≠ 0) q
lemma leading {F : P → A} {p : FormalMultilinearSeries ℂ P A}
    (hf : HasFPowerSeriesAt F p 0) (n : ℕ)
    (low : ∀ k < n, ∀ v, p k (fun _ => v) = 0) (v : P) :
    Tendsto (fun t : ℂ => (t^n)⁻¹ • F (t • v)) (𝓝[≠] 0) (𝓝 (p n (fun _ => v))) := by
  have tv : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun t : ℂ => t) (𝓝 0) (𝓝 0)).smul_const v
  have rem := (hf.isBigO_sub_partialSum_pow (n+1)).comp_tendsto tv
  have h : (fun t : ℂ => ‖t • v‖^(n+1)) =O[𝓝 0] (fun t => t^(n+1)) := by
    apply IsBigO.of_bound (‖v‖^(n+1))
    filter_upwards with t
    simp [norm_smul,mul_pow,norm_pow,mul_comm]
  have a := ((rem.trans h).trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_self n))).tendsto_inv_smul_nhds_zero
  have ps (t : ℂ) : p.partialSum (n+1) (t • v) = t^n • p n (fun _ => v) := by
    unfold FormalMultilinearSeries.partialSum
    rw [Finset.sum_range_succ,Finset.sum_eq_zero (fun i hi => low i (Finset.mem_range.mp hi) _),zero_add,
      (p n).map_smul_univ (fun _ => t) (fun _ => v)]
    simp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have b := a.norm
  rw [norm_zero] at b
  apply (b.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  simp only [Function.comp_apply,zero_add,ps,smul_sub,inv_smul_smul₀ (pow_ne_zero n hn)]

lemma pairCancel {F B G H : P → A} {z : ℂ} {N : ℕ} (hz : IsPrimitiveRoot z (2*N))
    (hm : z^N = -1) (hf : AnalyticAt ℂ F 0) (hb : AnalyticAt ℂ B 0)
    (hg : AnalyticAt ℂ G 0) (hh : AnalyticAt ℂ H 0)
    (g0 : G 0 = 1) (h0 : H 0 = 1) (f0 : F 0 = 1)
    (rel : ∀ v, B (rot z v) * G v = G v * F v)
    (rev : ∀ v, F (rot z v) * H v = H v * B v)
    (diag : ∀ v, F v * B (v.2,v.1) = 1) :
    (fun v => F v - 1) =O[𝓝 0] (fun v => ‖v‖^N) := by
  obtain ⟨p,hp⟩ := hf.sub (analyticAt_const (v := (1:A)))
  obtain ⟨q,hq⟩ := hb.sub (analyticAt_const (v := (1:A)))
  let w := fun (v : P) (t : ℂ) => t • v
  have tv (v : P) : Tendsto (w v) (𝓝[≠] 0) (𝓝 0) := by
    simpa [w] using ((tendsto_id : Tendsto (fun t : ℂ => t) (𝓝 0) (𝓝 0)).smul_const v).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  have van (n : ℕ) (hn : n < N) : ∀ v, p n (fun _ => v) = 0 ∧ q n (fun _ => v) = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have l := leading hp n (fun k hk v => (ih k hk (by omega) v).1)
      have r := leading hq n (fun k hk v => (ih k hk (by omega) v).2)
      have e (v : P) (t : ℂ) : t • rot z v = rot z (t • v) := by ext <;> simp [rot] <;> ring
      have a (v : P) : q n (fun _ => rot z v) = p n (fun _ => v) := by
        have gv := hg.continuousAt.tendsto.comp (tv v)
        rw [g0] at gv
        have u := (r (rot z v)).mul gv
        have b := gv.mul (l v)
        rw [mul_one] at u
        rw [one_mul] at b
        apply tendsto_nhds_unique u
        apply b.congr'
        filter_upwards with t
        simp only [Pi.sub_apply,w,Function.comp_apply,e,smul_mul_assoc,mul_smul_comm,
          sub_mul,mul_sub,one_mul,mul_one,rel]
      have b (v : P) : p n (fun _ => rot z v) = q n (fun _ => v) := by
        have gv := hh.continuousAt.tendsto.comp (tv v)
        rw [h0] at gv
        have u := (l (rot z v)).mul gv
        have d := gv.mul (r v)
        rw [mul_one] at u
        rw [one_mul] at d
        apply tendsto_nhds_unique u
        apply d.congr'
        filter_upwards with t
        simp only [Pi.sub_apply,w,Function.comp_apply,e,smul_mul_assoc,mul_smul_comm,
          sub_mul,mul_sub,one_mul,mul_one,rev]
      have c (v : P) : p n (fun _ => v) = -q n (fun _ => (v.2,v.1)) := by
        have fv := hf.continuousAt.tendsto.comp (tv v)
        rw [f0] at fv
        have u := (fv.mul (r (v.2,v.1))).neg
        rw [one_mul] at u
        apply tendsto_nhds_unique (l v)
        apply u.congr'
        filter_upwards with t
        simp only [Pi.sub_apply,w,Function.comp_apply,mul_smul_comm,mul_sub,mul_one]
        rw [show t • (v.2,v.1) = ((t • v).2,(t • v).1) from rfl,diag,← smul_neg,neg_sub]
      have d (v) := sphere hz hn (q n) (fun x => by rw [a,b]) v
      have zero (v) : p n (fun _ => v) = 0 := by
        apply noRes hz hm hn
        intro x
        have eq := c x
        rw [d] at eq
        rw [b,eq,neg_neg]
      intro v
      exact ⟨zero v,by rw [← b,zero]⟩
  have ps (v : P) : p.partialSum N v = 0 :=
    Finset.sum_eq_zero (fun i hi => (van i (Finset.mem_range.mp hi) v).1)
  simpa only [zero_add,ps,sub_zero,Pi.sub_apply] using hp.isBigO_sub_partialSum_pow N
def chain (f : ℕ → A) (n : ℕ) := (List.ofFn fun i : Fin n => f i.val).reverse.prod
@[simp] lemma c0 (f : ℕ → A) : chain f 0 = 1 := by simp [chain]
lemma cs (f : ℕ → A) (n : ℕ) : chain f (n+1) = f n * chain f n := by
  unfold chain; rw [List.ofFn_succ',List.concat_eq_append]; simp
lemma cf (f : ℕ → A) (n : ℕ) : chain f (n+1) = chain (fun i => f (i+1)) n * f 0 := by
  simp [chain,List.ofFn_succ]
lemma ca (f : ℕ → A) (n m : ℕ) :
    chain f (n+m) = chain (fun i => f (n+i)) m * chain f n := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc,cs,ih,cs,mul_assoc]

def node (z : ℂ) (v : P) (j : ℕ) := (z^j*v.1+(z⁻¹)^j*v.2)/4
def step (z : ℂ) (H : ℕ → A) (v : P) (j : ℕ) :=
  exp ((-Complex.I * (node z v j - node z v (j+1))) • H j)
def tour (z : ℂ) (H : ℕ → A) (m : ℕ) (v : P) := chain (step z H v) m
lemma astep (z : ℂ) (H : ℕ → A) (j : ℕ) :
    AnalyticAt ℂ (fun v => step z H v j) 0 := by
  have a (k) : AnalyticAt ℂ (fun v => node z v k) 0 := by
    unfold node
    simp only [div_eq_mul_inv]
    exact ((analyticAt_const.mul analyticAt_fst).add
      (analyticAt_const.mul analyticAt_snd)).mul analyticAt_const
  have b : AnalyticAt ℂ (fun v => (-Complex.I * (node z v j - node z v (j+1))) • H j) 0 :=
    (analyticAt_const.mul ((a j).sub (a (j+1)))).smul analyticAt_const
  apply AnalyticAt.comp _ b
  simp only [node,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero,zero_div,sub_zero,zero_smul]
  exact (exp_hasFPowerSeriesOnBall (𝕂 := ℂ) (𝔸 := A)).analyticAt
lemma atour (z : ℂ) (H : ℕ → A) (m : ℕ) : AnalyticAt ℂ (tour z H m) 0 := by
  induction m with
  | zero => rw [show tour z H 0 = fun _ => 1 by funext v; simp [tour]]; exact analyticAt_const
  | succ m ih =>
    have eq : tour z H (m+1) = (fun v => step z H v m) * tour z H m := by
      funext v; exact cs _ _
    rw [eq]
    exact (astep z H m).mul ih
lemma tour0 (z : ℂ) (H : ℕ → A) (m : ℕ) : tour z H m 0 = 1 := by
  unfold tour
  induction m with
  | zero => simp
  | succ m ih => rw [cs,ih]; simp [step,node]
lemma shift (z : ℂ) (H : ℕ → A) (m : ℕ) (hz : z^m = 1) (hh : H m = H 0) (v : P) :
    tour z (fun i => H (i+1)) m (rot z v) * step z H v 0 =
      step z H v 0 * tour z H m v := by
  have e : step z (fun i => H (i+1)) (rot z v) = fun i => step z H v (i+1) := by
    funext i
    simp only [step,node,rot,pow_succ,mul_assoc]
  have last : step z H v m = step z H v 0 := by
    simp [step,node,hh,pow_succ,hz,inv_pow]
  unfold tour
  rw [e,← cf,cs,last]
lemma undo (f g : ℕ → A) (m : ℕ) (h : ∀ i j, i+j+1=m → f i * g j = 1) :
    chain f m * chain g m = 1 := by
  induction m generalizing f g with
  | zero => simp
  | succ m ih =>
    rw [cs,cf g,mul_assoc,← mul_assoc (chain f m),ih f (fun i => g (i+1))
      (fun i j e => h i (j+1) (by omega)),one_mul]
    exact h _ _ rfl

def alt (a b : A) (j : ℕ) := if j%2=0 then a else b
omit [DecidableEq ι] in
lemma altNext (a b : A) : (fun i => alt a b (i+1)) = alt b a := by
  funext i
  unfold alt
  split_ifs <;> first | rfl | omega

lemma mirror (z : ℂ) {m : ℕ} (hz : z^m=1) (hm : m%2=0) (a b : A) (v : P)
    (i j : ℕ) (e : i+j+1=m) :
    step z (alt a b) v i * step z (alt b a) (v.2,v.1) j = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have u (k l : ℕ) (eq : k+l=m) : z^k = (z⁻¹)^l := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_right (by rw [← pow_add,add_comm,eq,hz])
  have t (k l : ℕ) (eq : k+l=m) : node z v k = node z (v.2,v.1) l := by
    unfold node
    rw [u k l eq,← u l k (by omega),add_comm]
  have h : alt a b i = alt b a j := by unfold alt; split_ifs <;> first | rfl | omega
  unfold step
  rw [t i (j+1) (by omega),t (i+1) j (by omega),h,← neg_sub (node z (v.2,v.1) (j+1)),
    mul_neg,neg_smul,← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,NormedSpace.exp_zero]

lemma smallTour (z : ℂ) {N : ℕ} (hz : IsPrimitiveRoot z (2*N)) (hm : z^N = -1) (a b : A) :
    (fun v => tour z (alt a b) (2*N) v - 1) =O[𝓝 0] (fun v => ‖v‖^N) := by
  apply pairCancel hz hm (atour z (alt a b) (2*N)) (atour z (alt b a) (2*N))
    (astep z (alt a b) 0) (astep z (alt b a) 0) (by simp [step,node])
    (by simp [step,node]) (tour0 _ _ _)
  · intro v
    simpa only [altNext] using shift z (alt a b) (2*N) hz.pow_eq_one (by simp [alt]) v
  · intro v
    simpa only [altNext] using shift z (alt b a) (2*N) hz.pow_eq_one (by simp [alt]) v
  · intro v
    exact undo _ _ _ (mirror z hz.pow_eq_one (by omega) a b v)

lemma halves (z : ℂ) {N : ℕ} (hz : IsPrimitiveRoot z (2*N)) (a b : A) (T : ℝ) :
    tour z (alt b a) N (T,T) * tour z (alt a b) (2*N) (T,T) =
      tour z (alt a b) N (T,T) := by
  unfold tour
  have eq : chain (step z (alt b a) (T,T)) N *
      chain (fun j => step z (alt a b) (T,T) (N+j)) N = 1 := by
    apply undo
    intro i j h
    exact mirror z hz.pow_eq_one (by omega) b a (T,T) i (N+j) (by omega)
  rw [two_mul,ca,← mul_assoc,eq,one_mul]
def root (K : ℕ) := Complex.exp (2 * Real.pi * Complex.I / (↑(2*(K+1) : ℕ) : ℂ))
lemma prim (K : ℕ) : IsPrimitiveRoot (root K) (2*(K+1)) := Complex.isPrimitiveRoot_exp _ (by omega)
lemma minus (K : ℕ) : root K ^ (K+1) = -1 := by
  unfold root
  rw [← Complex.exp_nat_mul,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  field_simp
lemma nodes (K j : ℕ) (T : ℝ) : node (root K) (T,T) j = (T:ℂ)/2 - uddTime K T j := by
  let θ := (j:ℝ)*Real.pi/(2*K+2)
  have e : root K ^ j = Complex.exp ((2*(θ:ℂ))*Complex.I) := by
    unfold root θ
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  unfold node
  rw [inv_pow,e,← Complex.exp_neg,← neg_mul,Complex.exp_mul_I,Complex.exp_mul_I,
    Complex.sin_neg,Complex.cos_neg,Complex.cos_two_mul]
  change _ = (T:ℂ)/2 - ((T * Real.sin θ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sin]
  linear_combination (T:ℂ) * (Complex.sin_sq_add_cos_sq θ)
lemma lastTime (K : ℕ) (T : ℝ) : uddTime K T (K+1) = T := by
  unfold uddTime
  rw [show ((↑(K+1 : ℕ)):ℝ)*Real.pi/(2*K+2) = Real.pi/2 by push_cast; field_simp,
    Real.sin_pi_div_two,one_pow,mul_one]
def seg (a : A) (t : ℝ) := exp ((-(Complex.I * (t:ℂ))) • a)
def pulse (K : ℕ) (T : ℝ) (j : ℕ) := uddTime K T (j+1) - uddTime K T j
def run (K : ℕ) (T : ℝ) (a b : A) (n : ℕ) :=
  chain (fun i => seg (alt a b i) (pulse K T i)) n
lemma asTour (K : ℕ) (T : ℝ) (a b : A) (n : ℕ) :
    run K T a b n = tour (root K) (alt a b) n (T,T) := by
  unfold run tour
  congr 1
  funext i
  unfold seg step pulse
  rw [nodes,nodes,Complex.ofReal_sub,sub_sub_sub_cancel_left,neg_mul]

lemma swap (x a b : A) (hx : x*x=1) (hab : x*a*x=b) (t : ℝ) :
    x * seg a t * x = seg b t := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let u : Aˣ := ⟨x,x,hx,hx⟩
  have e := NormedSpace.exp_units_conj u ((-(Complex.I * (t:ℂ))) • a)
  change exp (x * _ * x) = x * _ * x at e
  unfold seg
  rw [← e,mul_smul_comm,smul_mul_assoc,hab]

lemma toggle (x a b : A) (hx : x*x=1) (hab : x*a*x=b) (K : ℕ) (T : ℝ) (n : ℕ) :
    chain (fun i => x * seg a (pulse K T i)) n =
      (if n%2=0 then 1 else x) * run K T a b n := by
  unfold run
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cs,ih,cs (fun i => seg (alt a b i) (pulse K T i))]
    by_cases h : n%2=0
    · simp [alt,h,show (n+1)%2≠0 by omega,mul_assoc]
    · simp only [alt,h,ite_false,show (n+1)%2=0 by omega,ite_true,one_mul]
      rw [← mul_assoc,swap x a b hx hab]
lemma segU (a : A) (h : a.IsHermitian) (t : ℝ) : (seg a t)ᴴ * seg a t = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [← Matrix.star_eq_conjTranspose]
  apply (exp_mem_unitary_of_mem_skewAdjoint (x := (-(Complex.I * (t:ℂ))) • a) ?_).1
  change star _ = -_
  rw [star_smul,Matrix.star_eq_conjTranspose,h.eq]
  simp
lemma runU (a b : A) (ha : a.IsHermitian) (hb : b.IsHermitian) (K : ℕ) (T : ℝ) (n : ℕ) :
    (run K T a b n)ᴴ * run K T a b n = 1 := by
  unfold run
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (alt a b n).IsHermitian := by unfold alt; split <;> assumption
    rw [cs,conjTranspose_mul,mul_assoc,← mul_assoc (seg _ _)ᴴ,segU _ h,one_mul,ih]
lemma runSwap (x a b : A) (hx : x*x=1) (hab : x*a*x=b) (K : ℕ) (T : ℝ) (n : ℕ) :
    x * run K T a b n * x = run K T b a n := by
  have hba : x*b*x=a := by rw [← hab,← mul_assoc,← mul_assoc,hx,one_mul,mul_assoc,hx,mul_one]
  unfold run
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    have h : x*alt a b n*x=alt b a n := by unfold alt; split <;> assumption
    rw [cs,cs (fun i => seg (alt b a i) (pulse K T i)),← ih,← swap x _ _ hx h]
    simp only [mul_assoc,← mul_assoc x x,hx,one_mul]
variable {b : Type} [Fintype b] [DecidableEq b]
local notation "Z" => Matrix (Fin 2 × b) (Fin 2 × b) ℂ
local notation "B" => Matrix b b ℂ
def X (b : Type) [DecidableEq b] := liftSys b (pauli 1)
def Zed (b : Type) [DecidableEq b] := liftSys b (pauli 3)
def ham (u v : B) := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ u + pauli 3 ⊗ₖ v
lemma xx : X b * X b = 1 := by
  have e : pauli 1 * pauli 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli,Matrix.mul_apply,Fin.sum_univ_two]
  unfold X liftSys
  rw [← mul_kronecker_mul,e,one_mul,one_kronecker_one]
omit [Fintype b] in
lemma xh : (X b)ᴴ = X b := by
  have e : (pauli 1)ᴴ = pauli 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]
  unfold X liftSys
  rw [conjTranspose_kronecker,e,conjTranspose_one]
omit [Fintype b] [DecidableEq b] in
lemma hamH (u v : B) (hu : u.IsHermitian) (hv : v.IsHermitian) : (ham u v).IsHermitian := by
  have e : (pauli 3)ᴴ = pauli 3 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]
  unfold ham Matrix.IsHermitian
  rw [conjTranspose_add,conjTranspose_kronecker,conjTranspose_kronecker,e,hu.eq,hv.eq,conjTranspose_one]
lemma flipH (u v : B) : X b * ham u v * X b = ham u (-v) := by
  have e : pauli 1 * pauli 3 * pauli 1 = -pauli 3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli,Matrix.mul_apply,Fin.sum_univ_two]
  have c : X b * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ u) =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ u) * X b := by
    unfold X liftSys; rw [← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,one_mul,mul_one]
  unfold ham
  rw [mul_add,add_mul,c,mul_assoc _ (X b),xx,mul_one]
  unfold X liftSys
  rw [← mul_kronecker_mul,← mul_kronecker_mul,e,one_mul,mul_one]
  ext i j
  simp [Matrix.kroneckerMap_apply]
lemma physical (K : ℕ) (T : ℝ) (u v : B) :
    uddPropagator K u v T = run K T (ham u v) (ham u (-v)) (K+1) := by
  change seg (ham u v) (T-uddTime K T (uddPulseCount K)) *
    chain (fun i => X b * seg (ham u v) (pulse K T i)) (uddPulseCount K) = _
  rw [toggle _ _ _ xx (flipH u v)]
  unfold uddPulseCount
  split
  · rename_i h
    have e := Nat.even_iff.mp h
    unfold run
    rw [if_pos e,one_mul,cs]
    simp [alt,e,pulse,lastTime]
  · rename_i h
    have e : (K+1)%2=0 := by rw [Nat.even_iff] at h; omega
    rw [if_pos e,one_mul,lastTime,sub_self]
    simp [seg]
lemma zcomm (u v : B) : Commute (Zed b) (ham u v) := by
  unfold Zed liftSys ham
  apply Commute.add_right <;> unfold Commute SemiconjBy <;>
    rw [← mul_kronecker_mul,← mul_kronecker_mul] <;> simp
lemma runC (x a b : A) (ha : Commute x a) (hb : Commute x b) (K : ℕ) (T : ℝ) (n : ℕ) :
    Commute x (run K T a b n) := by
  unfold run
  induction n with
  | zero => rw [c0]; exact Commute.one_right _
  | succ n ih =>
    rw [cs]
    have h : Commute x (alt a b n) := by unfold alt; split <;> assumption
    exact (h.smul_right _).exp_right.mul_right ih

local notation "S" => Matrix (Fin 2) (Fin 2) ℂ
lemma allComm (C : Z) (xc : Commute (X b) C) (zc : Commute (Zed b) C) (w : S) :
    Commute (liftSys b w) C := by
  let a := (w 0 0 + w 1 1)/2
  let d := (w 0 0 - w 1 1)/2
  let p := (w 1 0 + w 0 1)/2
  let q := (w 1 0 - w 0 1)/2
  have e : w = a • (1:S) + d • pauli 3 + p • pauli 1 + q • (pauli 1 * pauli 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a,d,p,q,pauli] <;> ring
  have m : (pauli 1 * pauli 3) ⊗ₖ (1:B) = X b * Zed b := by
    unfold X Zed liftSys
    rw [← mul_kronecker_mul,one_mul]
  rw [e]
  unfold liftSys
  simp only [add_kronecker,smul_kronecker,one_kronecker_one,m]
  exact ((((Commute.one_left C).smul_left a).add_left (zc.smul_left d)).add_left
    (xc.smul_left p)).add_left ((xc.mul_left zc).smul_left q)

lemma center (u v : B) (K : ℕ) (T : ℝ) (w : S) :
    Commute (liftSys b w)
      ((2:ℂ)⁻¹ • (run K T (ham u v) (ham u (-v)) (K+1) +
        run K T (ham u (-v)) (ham u v) (K+1))) := by
  apply Commute.smul_right
  apply allComm
  · have h := runSwap _ _ _ xx (flipH u v) K T (K+1)
    rw [← h]
    unfold Commute SemiconjBy
    rw [mul_add,add_mul]
    simp only [mul_assoc,← mul_assoc (X b) (X b),xx,one_mul,mul_one,add_comm]
  · exact (runC _ _ _ (zcomm u v) (zcomm u (-v)) _ _ _).add_right
      (runC _ _ _ (zcomm u (-v)) (zcomm u v) _ _ _)
end Uhrig
open WildeQIT (partialTraceRight partialTraceLeft)
open QAlgorithms (traceNorm)
open scoped MatrixOrder ComplexOrder
namespace XY
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ
lemma unitBound : ‖(1 : A)‖ ≤ 1 := by
  have e := CStarRing.norm_star_mul_self (x := (1 : A))
  rw [star_one,one_mul] at e
  nlinarith

lemma left {x : A} (h : ‖x‖ ≤ 1) (y : A) : ‖x*y‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (one_mul _).le)
noncomputable def act (g x : A) := g*x*gᴴ
lemma usmall {g : A} (h : gᴴ*g=1) : ‖g‖ ≤ 1 := by
  have b : ‖star g * g‖ ≤ 1 := by rw [Matrix.star_eq_conjTranspose,h]; exact unitBound
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

variable {b : Type} [Fintype b] [DecidableEq b]
lemma tn (x : A) : traceNorm x = (CFC.abs x).trace.re := by
  unfold traceNorm CFC.abs
  rw [CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg x),cfcₙ_eq_cfc]
  rfl

lemma polar (x : A) :
    ∃ u : A, ‖u‖ ≤ 1 ∧ u * CFC.abs x = x ∧ star u * x = CFC.abs x := by
  let p := CFC.abs x
  let q := cfc (fun t : ℝ => t⁻¹) p
  have hp : IsSelfAdjoint p := .of_nonneg (CFC.abs_nonneg x)
  have hq : star q = q := by unfold q; rw [← cfc_star]; simp
  have sq : star x * x = p * p := (CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg x)).symm
  have cont (f : ℝ → ℝ) := p.finite_real_spectrum.continuousOn f
  have qp : q * p * p = p := by
    unfold q
    have e := cfc_mul (fun t : ℝ => t⁻¹) id p (cont _) (cont _)
    have f := cfc_mul (fun t : ℝ => t⁻¹ * id t) id p (cont _) (cont _)
    rw [cfc_id ℝ p hp] at e f
    rw [← e,← f]
    exact (cfc_congr (g := id) (fun t _ => by by_cases z : t = 0 <;> simp [z])).trans (cfc_id ℝ p hp)
  have unit : q*p ≤ 1 := by
    have e : q*p = cfc (fun t : ℝ => t⁻¹*id t) p := by
      rw [cfc_mul (fun t : ℝ => t⁻¹) id p (cont _) (cont _),cfc_id ℝ p hp]
    rw [e,← cfc_one ℝ p hp,cfc_le_iff _ _ p (cont _) (cont _) hp]
    intro t _
    change t⁻¹*t ≤ 1
    by_cases z : t = 0 <;> simp [z]
  have pq : p*q = q*p := by
    have e := cfc_mul (fun t : ℝ => t⁻¹) id p (cont _) (cont _)
    have f := cfc_mul id (fun t : ℝ => t⁻¹) p (cont _) (cont _)
    rw [cfc_id ℝ p hp] at e f
    unfold q
    rw [← f,← e]
    exact cfc_congr (fun t _ => mul_comm _ _)
  have ux : star (x*q) * x = p := by rw [star_mul,hq,mul_assoc,sq,← mul_assoc,qp]
  have uu : star (x*q) * (x*q) = q*p := by rw [← mul_assoc,ux,pq]
  refine ⟨x*q,?_,?_,ux⟩
  · have h := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg (x*q))).mpr
      (uu.le.trans unit)
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  · apply sub_eq_zero.mp
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    change star (x*q*p - x) * (x*q*p - x) = 0
    have e : star x * (x*q) = p := by simpa [hp.star_eq] using congrArg star ux
    rw [star_sub,star_mul,hp.star_eq,sub_mul,mul_sub,mul_sub,
      ← mul_assoc (star x),e,mul_assoc p,← mul_assoc (star (x*q)),uu,qp,
      mul_assoc p,ux,sq,sub_self]

omit [DecidableEq ι] in
lemma traceMono {x y : A} (h : x ≤ y) : x.trace.re ≤ y.trace.re :=
  (Complex.le_def.mp ((Matrix.tracePositiveLinearMap ι ℂ ℂ).monotone h)).1

lemma posTrace (x p : A) (hp : 0 ≤ p) : (x*p).trace.re ≤ ‖x‖ * p.trace.re := by
  let s := CFC.sqrt p
  have hs : star s = s := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg p)).star_eq
  have sq : s*s = p := CFC.sqrt_mul_sqrt_self _ hp
  have sa : IsSelfAdjoint (x + star x) := by change star _ = _; simp [add_comm]
  have h := traceMono (star_left_conjugate_le_conjugate sa.le_algebraMap_norm_self s)
  rw [hs,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,sq,
    Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    Matrix.trace_mul_cycle,sq,mul_add,Matrix.trace_add,Complex.add_re] at h
  have eq : (p*star x).trace.re = (x*p).trace.re := by
    have e := congrArg Complex.re (Matrix.trace_conjTranspose (x*p))
    simpa [← Matrix.star_eq_conjTranspose,star_mul,(IsSelfAdjoint.of_nonneg hp).star_eq] using e
  rw [eq,Matrix.trace_mul_comm] at h
  have nn : 0 ≤ p.trace.re := by simpa using traceMono hp
  have b := norm_add_le x (star x)
  rw [norm_star] at b
  nlinarith [mul_le_mul_of_nonneg_right b nn]

lemma dualBound (x y : A) (hy : traceNorm y ≤ 1) : (x*y).trace.re ≤ ‖x‖ := by
  obtain ⟨u,hu,e,_⟩ := polar y
  rw [← e,← mul_assoc]
  rw [tn] at hy
  exact (posTrace _ _ (CFC.abs_nonneg y)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)))

lemma testBound (w a y b : A) (hw : ‖w‖ ≤ 1) (hy : traceNorm y ≤ 1) :
    (w*(a*y*bᴴ)).trace.re ≤ ‖a‖*‖b‖ := by
  rw [← mul_assoc,← mul_assoc,Matrix.trace_mul_cycle]
  apply (dualBound _ _ hy).trans
  apply (norm_mul_le _ _).trans
  rw [← Matrix.star_eq_conjTranspose,norm_star,mul_comm ‖a‖]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hw)) (norm_nonneg _)
variable {κ : Type} [Fintype κ] [Nonempty κ]
noncomputable def avg (f : κ → A) : A :=
  (Fintype.card κ : ℝ)⁻¹ • ∑ i, f i
local notation "B" => Matrix b b ℂ
noncomputable def sys (b : Type) [DecidableEq b] [Fintype b] :
    A →⋆ₐ[ℂ] Matrix (ι × b) (ι × b) ℂ where
  toFun x := liftSys b x
  map_one' := one_kronecker_one
  map_zero' := by simp [liftSys]
  map_add' _ _ := add_kronecker _ _ _
  map_mul' x y := by unfold liftSys; rw [← mul_kronecker_mul,one_mul]
  commutes' r := by
    unfold liftSys
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,smul_kronecker,one_kronecker_one]
  map_star' x := by simp [liftSys,Matrix.star_eq_conjTranspose,conjTranspose_kronecker]

omit [DecidableEq ι] in
lemma ptr (w : A) (x : Matrix (ι × b) (ι × b) ℂ) :
    (w * partialTraceRight x).trace = (liftSys b w * x).trace := by
  simp [partialTraceRight,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,
    liftSys,Matrix.one_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

lemma reduce (ρ : A) (σ : B) (ht : σ.trace = 1)
    (x : Matrix (ι × b) (ι × b) ℂ) {r : ℝ}
    (h : ∀ w : A, ‖w‖ ≤ 1 → (liftSys b w * (x - ρ ⊗ₖ σ)).trace.re ≤ r) :
    traceNorm (partialTraceRight x - ρ) ≤ r := by
  obtain ⟨v,hv,_,e⟩ := polar (partialTraceRight x - ρ)
  rw [tn,← e,mul_sub,Matrix.trace_sub,ptr]
  have z := h (star v) (by rwa [norm_star])
  unfold liftSys at *
  rw [mul_sub,Matrix.trace_sub,← mul_kronecker_mul,one_mul,trace_kronecker,ht,mul_one] at z
  exact z

lemma commBound (w d : A) (hw : ‖w‖ ≤ 1) :
    ‖w*d-d*w‖ ≤ 2*‖d‖ := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (left hw d)
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hw)))

lemma diff (w y u d : A) (hu : uᴴ*u = 1) (hc : w*(u-d) = (u-d)*w) :
    (w*(act u y-y)).trace = ((w*d-d*w)*y*uᴴ).trace := by
  rw [mul_sub,sub_mul] at hc
  have e : w*d-d*w = w*u-u*w := by
    rw [show w*u = u*w-d*w+w*d from sub_eq_iff_eq_add.mp hc]
    abel
  unfold act
  rw [e,sub_mul,sub_mul,mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_mul_cycle (u*w),← mul_assoc uᴴ,hu,one_mul]
  simp only [mul_assoc]

lemma averageError (w y c : A) (d : κ → A) (hw : ‖w‖ ≤ 1) (hy : traceNorm y ≤ 1)
    (hc : w*c=c*w) (hu : ∀ i, (c+d i)ᴴ*(c+d i)=1) (hz : ∑ i, d i = 0)
    {r : ℝ} (hd : ∀ i, ‖d i‖ ≤ r) :
    (w*(avg (fun i => act (c+d i) y)-y)).trace.re ≤ 2*r^2 := by
  have t (i) := diff w y (c+d i) (d i) (hu i) (by simpa using hc)
  have z : ∑ i, (w*d i-d i*w)*y*cᴴ = 0 := by
    rw [← Finset.sum_mul,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
      ← Finset.sum_mul,hz,mul_zero,zero_mul,sub_self,zero_mul,zero_mul]
  have e : ∑ i, (w*(act (c+d i) y-y)).trace =
      ∑ i, ((w*d i-d i*w)*y*(d i)ᴴ).trace := by
    simp only [t,conjTranspose_add,mul_add,Matrix.trace_add,Finset.sum_add_distrib]
    rw [← Matrix.trace_sum,z,Matrix.trace_zero,zero_add]
  have hn : 0 < (Fintype.card κ : ℝ) := by positivity
  have a : avg (fun i => act (c+d i) y)-y = avg (fun i => act (c+d i) y-y) := by
    unfold avg
    rw [Finset.sum_sub_distrib,smul_sub,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn.ne']
  rw [a,avg,mul_smul_comm,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    inv_mul_le_iff₀ hn,Finset.mul_sum,Matrix.trace_sum,e,Complex.re_sum]
  suffices ∀ i, ((w*d i-d i*w)*y*(d i)ᴴ).trace.re ≤ 2*r^2 from
    (Finset.sum_le_sum (fun i _ => this i)).trans (by simp)
  intro i
  have b := testBound (1:A) (w*d i-d i*w) y (d i) unitBound hy
  rw [one_mul] at b
  apply b.trans
  rw [sq,← mul_assoc]
  exact mul_le_mul ((commBound _ _ hw).trans (by gcongr; exact hd i)) (hd i)
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hd i)))

lemma density (y : A) (h : IsDensity y) : traceNorm y ≤ 1 := by
  obtain ⟨v,hv,_,e⟩ := polar y
  rw [tn,← e]
  apply (posTrace _ _ (Matrix.nonneg_iff_posSemidef.mpr h.1)).trans
  simpa [h.2] using hv

end XY
open XY Uhrig
theorem solution {b : Type} [Fintype b] [DecidableEq b]
    (BI BZ : Matrix b b ℂ) (hBI : BI.IsHermitian) (hBZ : BZ.IsHermitian)
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T0 : ℝ, 0 < T0 ∧
      ∀ T : ℝ, 0 < T → T ≤ T0 →
        ∀ (ρS : Matrix (Fin 2) (Fin 2) ℂ) (ρB : Matrix b b ℂ), IsDensity ρS → IsDensity ρB →
          QAlgorithms.traceNorm (randomizedUDDState K BI BZ T ρS ρB - ρS) / 2 ≤
            C * T ^ (2 * K + 2) := by
  let a := ham BI BZ
  let b' := ham BI (-BZ)
  have ha := hamH BI BZ hBI hBZ
  have hb := hamH BI (-BZ) hBI hBZ.neg
  obtain ⟨c,hc,ho⟩ := (smallTour (root K) (prim K) (minus K) a b').exists_pos
  have tv : Tendsto (fun t : ℝ => ((t:ℂ),(t:ℂ))) (𝓝 0) (𝓝 (0:P)) := by
    change Tendsto (fun t : ℝ => ((t:ℂ),(t:ℂ))) (𝓝 0) (𝓝 ((0:ℂ),(0:ℂ)))
    simpa using (Complex.continuous_ofReal.prodMk Complex.continuous_ofReal).tendsto (0:ℝ)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (tv.eventually ho.bound)
  refine ⟨c^2,by positivity,δ/2,by positivity,?_⟩
  intro T ht hu ρS ρB hρS hρB
  have bound := h (show dist T 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; linarith)
  simp only [Prod.norm_def,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,max_self,
    Real.norm_of_nonneg (pow_nonneg ht.le _)] at bound
  let U := run K T a b' (K+1)
  let V := run K T b' a (K+1)
  have u : Uᴴ*U=1 := runU a b' ha hb _ _ _
  have v : Vᴴ*V=1 := runU b' a hb ha _ _ _
  have eq : V * tour (root K) (alt a b') (2*(K+1)) (T,T) = U := by
    unfold U V
    rw [asTour,asTour]
    exact halves _ (prim K) a b' T
  have uv : ‖U-V‖ ≤ c*T^(K+1) := by
    have d := (XY.left (usmall v) (tour (root K) (alt a b') (2*(K+1)) (T,T) - 1)).trans bound
    rwa [mul_sub,eq,mul_one] at d
  let C := (2:ℂ)⁻¹ • (U+V)
  let r := (2:ℂ)⁻¹ • (U-V)
  let d : Fin 2 → Matrix (Fin 2 × b) (Fin 2 × b) ℂ := ![r,-r]
  have plus : C+d 0=U := by
    change C+r=U
    unfold C r
    rw [← smul_add,show U+V+(U-V)= (2:ℂ) • U by rw [two_smul]; abel,inv_smul_smul₀ (by norm_num)]
  have sub : C+d 1=V := by
    change C+ -r=V
    unfold C r
    rw [← sub_eq_add_neg,← smul_sub,show U+V-(U-V)= (2:ℂ) • V by rw [two_smul]; abel,inv_smul_smul₀ (by norm_num)]
  have hd (i) : ‖d i‖ ≤ c*T^(K+1) := by
    have rr : ‖r‖ ≤ c*T^(K+1) := by
      unfold r
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans uv
    fin_cases i <;> simpa [d] using rr
  have unit (i) : (C+d i)ᴴ*(C+d i)=1 := by
    fin_cases i
    · change (C+d 0)ᴴ*(C+d 0)=1
      rwa [plus]
    · change (C+d 1)ᴴ*(C+d 1)=1
      rwa [sub]
  let y := ρS ⊗ₖ ρB
  have hy : traceNorm y ≤ 1 := density _ ⟨hρS.1.kronecker hρB.1,by
    unfold y
    rw [trace_kronecker,hρS.2,hρB.2,one_mul]⟩
  have ch : randomizedUDDState K BI BZ T ρS ρB =
      partialTraceRight (avg (fun i => act (C+d i) y)) := by
    have e : X b * U * (X b)ᴴ = V := by
      rw [xh]
      exact runSwap _ _ _ xx (flipH BI BZ) K T _
    have e0 : liftSys b (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := one_kronecker_one
    unfold randomizedUDDState randChannel avg
    rw [← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_natCast,physical,
      Fin.sum_univ_two,Fin.sum_univ_two,plus,sub]
    change partialTraceRight (_ • (conjChannel (liftSys b (1:Matrix (Fin 2) (Fin 2) ℂ) * U *
      (liftSys b (1:Matrix (Fin 2) (Fin 2) ℂ))ᴴ) y + conjChannel (X b * U * (X b)ᴴ) y)) = _
    rw [e0,conjTranspose_one,one_mul,mul_one,e]
    rfl
  rw [ch]
  have est : traceNorm (partialTraceRight (avg (fun i => act (C+d i) y)) - ρS) ≤
      2*(c*T^(K+1))^2 := by
    apply reduce ρS ρB hρB.2
    intro w hw
    exact averageError _ y C d ((NonUnitalStarAlgHom.norm_apply_le (sys b) w).trans hw)
      hy (center BI BZ K T w).eq unit (by simp [d,Fin.sum_univ_two]) hd
  apply (div_le_div_of_nonneg_right est (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [show 2*K+2=(K+1)*2 by omega,pow_mul]
  exact le_of_eq (by ring)
