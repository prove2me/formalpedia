-- Prove2me | solution 1 for P02ATheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T23:55:38.321478+00:00
-- url     : https://prove2.me/submissions/0839f5e1-4d58-4194-8512-ed1ba9e5bb74

module
public import Definitions.hex_7c.hex_69.Def_P02AResult
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 550000
namespace OneBit
open Finset
variable {n k m : ℕ} {I : Type}

private theorem rowTest (G : I → Row n) (t : Row n) (S : Finset I) :
    Witness G t S ↔ (∑ i ∈ S, G i) = t := by
  constructor
  · intro h;apply LinearMap.ext;intro x
    have basis : x=∑ j, x j • (Pi.single j (1:F) : Input n) := by
      funext i;rw [sum_apply,sum_eq_single i]
      · simp
      · intro j _ hj;simp [Ne.symm hj]
      · simp
    rw [basis,map_sum,map_sum]
    apply sum_congr rfl;intro j _;rw [map_smul,map_smul,LinearMap.sum_apply,h]
  · rintro rfl;intro j;rw [LinearMap.sum_apply]

private theorem decode (G : I → Row n) (t : Row n) (k) :
    Recover G t k ↔ ∃ S : Finset I, S.card ≤ k ∧ Witness G t S := by
  constructor
  · rintro ⟨S,b,h⟩
    let L := fun i : S => G i.val
    have small : (⨅ i, (L i).ker) ≤ t.ker := by
      intro x hx;rw [LinearMap.mem_ker,←map_zero t]
      apply h;intro i hi;rw [map_zero];exact (Submodule.mem_iInf _).mp hx ⟨i,hi⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (mem_span_of_iInf_ker_le_ker small)
    let J := univ.filter (fun i : S => c i = 1)
    let T := J.map (Function.Embedding.subtype fun i => i∈S)
    have bound : T.card ≤ k := by
      unfold T;rw [card_map];apply le_trans (card_le_univ _);simpa using b
    refine ⟨T,bound,(rowTest G t T).mpr ?_⟩
    rw [←hc];unfold T J;rw [sum_map,sum_filter]
    apply sum_congr rfl;intro i _
    rcases (show ∀ z : F, z=0 ∨ z=1 by decide) (c i) with z|z <;> simp [z,L]
  · rintro ⟨S,b,h⟩;refine ⟨S,b,?_⟩
    rw [←(rowTest G t S).mp h];intro x y e
    rw [LinearMap.sum_apply,LinearMap.sum_apply];exact sum_congr rfl e

private theorem entry (S : Finset (Fin n)) (j) : row S (Pi.single j 1) = if j∈S then 1 else 0 := by
  simp [row,LinearMap.sum_apply,Pi.single_apply]
private theorem agree (T : Family m k) (S : Finset (Fin m ⊕ Fin (3*k))) :
    Witness (matrix T) (row univ) S ↔ ∀ j, (incid (extend T) S j : F) = 1 := by
  unfold Witness matrix incid;simp only [Function.comp_apply,entry,sum_boole,mem_univ,if_true]
private theorem balance (T : Family m k) (size : ∀ i, (T i).card=3)
    (S : Finset (Fin m ⊕ Fin (3*k))) (bound : S.card ≤ k)
    (accept : ∀ j, (incid (extend T) S j : F) = 1) :
    S.card=k ∧ (∀ i∈S, (extend T i).card=3) ∧ ∀ j, incid (extend T) S j=1 := by
  have pos (j) : 1 ≤ incid (extend T) S j := by
    by_contra! low;have z : incid (extend T) S j=0 := by omega
    have := accept j;simp [z] at this
  have cap (i) : (extend T i).card ≤ 3 := by cases i <;> simp [extend,size]
  have both : (∑ j, incid (extend T) S j) = ∑ i ∈ S, (extend T i).card := by
    unfold incid
    have count (j) : (S.filter fun i => j ∈ extend T i).card = ∑ i ∈ S, if j ∈ extend T i then 1 else (0:ℕ) := by simp
    simp_rw [count];rw [sum_comm];simp
  have L := sum_le_sum (s:=univ) (f:=fun _ => 1) (g:=incid (extend T) S) (fun j _ => pos j)
  have H := sum_le_sum (s:=S) (f:=fun i => (extend T i).card) (g:=fun _ => 3) (fun i _ => cap i)
  have l : (∑ _j : Fin (3*k), (1:ℕ)) = 3*k := by simp
  have r : (∑ _i ∈ S, (3:ℕ)) = S.card*3 := by simp
  refine ⟨by omega,(sum_eq_sum_iff_of_le (s:=S) (g:=fun _ => 3) (fun i _ => cap i)).mp (by omega),?_⟩
  have f := (sum_eq_sum_iff_of_le (s:=univ) (f:=fun _ => 1) (g:=incid (extend T) S)
    (fun j _ => pos j)).mp (by omega)
  exact fun j => (f j (mem_univ _)).symm

private theorem x3c (T : Family m k) (size : ∀ i, (T i).card=3) :
    Exact T ↔ Recover (matrix T) (row univ) k := by
  let inj : Fin m ↪ (Fin m ⊕ Fin (3*k)) := Function.Embedding.inl
  have lift (S : Finset (Fin m)) (j) : incid (extend T) (S.map inj) j = incid T S j := by
    unfold incid;rw [filter_map,card_map];rfl
  rw [decode];constructor
  · rintro ⟨S,h,c⟩;refine ⟨S.map inj,by rw [card_map,h],(agree T _).mpr ?_⟩
    intro j;rw [lift,c,Nat.cast_one]
  · rintro ⟨S,b,h⟩
    obtain ⟨a,full,exactly⟩ := balance T size S b ((agree T S).mp h)
    have eq : S.toLeft.map inj=S := by
      ext i;cases i with
      | inl i => simp [inj]
      | inr j =>
        have no : Sum.inr j ∉ S := by intro he;have := full _ he;simp [extend] at this
        simp [inj,no]
    refine ⟨S.toLeft,by rw [←card_map (f:=inj),eq,a],?_⟩
    intro j;rw [←lift,eq,exactly]
private theorem result : Characterization := by
  refine ⟨fun _ _ => decode,?_⟩
  intro m k T h;refine ⟨?_,by simp,x3c T h⟩
  intro x y e;funext j
  have w := congrFun e (.inr j);simpa [matrix,extend,row] using w
end OneBit

theorem solution : OneBit.Characterization := by
  exact OneBit.result
