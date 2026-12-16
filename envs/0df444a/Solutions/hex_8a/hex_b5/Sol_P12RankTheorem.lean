-- Prove2me | solution 1 for P12RankTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:23:35.245104+00:00
-- url     : https://prove2.me/submissions/ba1ea3d5-5f35-4022-bfcd-fb149786377d

module
public import Definitions.hex_ec.hex_fa.Def_P12RankResult
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 550000
noncomputable section
namespace RankCover
open Module Finset Classical
variable {n g : ℕ} {D : Network n g} {U W : Space n g}

private theorem clean (D : Network n g) : ∀ h U,
    (search D h U).length ≤ 2^h ∧
    ∀ W ∈ search D h U, covers D W ∧ finrank F W ≤ finrank F U + h := by
  intro h;induction h with
  | zero =>
    intro U;rw [search];split
    · next e => simp [e]
    · simp
  | succ h ih =>
    intro U;rw [search];split
    · next w =>
        have l := ih (add U (D.l w.choose).row)
        have r := ih (add U (D.r w.choose).row)
        have il : finrank F (add U (D.l w.choose).row) = finrank F U+1 :=
          Submodule.finrank_sup_span_singleton w.choose_spec.1
        have ir : finrank F (add U (D.r w.choose).row) = finrank F U+1 :=
          Submodule.finrank_sup_span_singleton w.choose_spec.2
        constructor
        · rw [List.length_append,pow_succ];have := l.1;have := r.1;omega
        · intro W hw;rcases List.mem_append.mp hw with a|a
          · obtain ⟨p,q⟩ := l.2 W a;exact ⟨p,by omega⟩
          · obtain ⟨p,q⟩ := r.2 W a;exact ⟨p,by omega⟩
    · next no =>
        have ok : covers D U := by intro i;by_contra! e;exact no ⟨i,e⟩
        exact ⟨show 1≤2^(h+1) from Nat.one_le_pow _ _ (by decide),fun W hw => by
          obtain rfl := List.mem_singleton.mp hw;exact ⟨ok,Nat.le_add_right ..⟩⟩

private theorem find (D : Network n g) (W : Space n g) (cov : covers D W) :
    ∀ h U, U ≤ W → finrank F W ≤ finrank F U+h → search D h U ≠ [] := by
  intro h;induction h with
  | zero =>
    intro U le he;have eq := Submodule.eq_of_le_of_finrank_eq le (le_antisymm (Submodule.finrank_mono le) he)
    simp [search,eq,cov]
  | succ h ih =>
    intro U le he;rw [search];split
    · next w =>
        have child (p : Row n g) (a : p∈W) (b : p∉U) : search D h (add U p) ≠ [] := by
          apply ih
          · exact sup_le le (Submodule.span_le.mpr (by rintro _ rfl;exact a))
          · rw [add,Submodule.finrank_sup_span_singleton b];omega
        rcases cov w.choose with l|r
        · exact fun hh => child _ l w.choose_spec.1 (List.append_eq_nil_iff.mp hh).1
        · exact fun hh => child _ r w.choose_spec.2 (List.append_eq_nil_iff.mp hh).2
    · simp

private theorem unique (D : Network n g) (x y : Trace n g) (hx : accepts D x) (hy : accepts D y)
    (e : input x = input y) : x=y := by
  have step : ∀ t (i : Fin g), i.val < t → x (.inr i) = y (.inr i) := by
    intro t;induction t with
    | zero => intro i h;omega
    | succ t ih =>
      intro i h
      obtain ⟨a,b⟩ := D.before i x y e (fun j hj => ih j (by omega))
      rw [hx.1 i,hy.1 i,a,b]
  funext i;cases i with
  | inl i => exact congrFun e i
  | inr i => exact step g i i.isLt

private theorem evalTag (z : Trace n g) (p : Form n g) (h : p.row ∈ U) :
    observed U (tag U z) p h = value p z := by
  let ev : U →ₗ[F] F := {
    toFun := fun v => v.val z
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }
  have e : (finBasis F U).constr F (tag U z) = ev := by
    apply (finBasis F U).ext;intro i;rw [Module.Basis.constr_basis];rfl
  unfold observed;rw [e];rfl
private theorem mulAt (z : Trace n g) (ok : covers D U) (i : Fin g) :
    value (gate D U (tag U z) i) z = value (D.l i) z * value (D.r i) z := by
  have sc (x : F) (f : Form n g) : value (scale x f) z = x * value f z := by
    simp [scale,value,mul_add]
  unfold gate;split
  · rw [sc,evalTag]
  · next h => rw [dif_pos ((ok i).resolve_left h),sc,evalTag,mul_comm]
private theorem linearize (ok : covers D U) (z : Trace n g) (u) :
    matrixOf D U u z = rhs D U u ↔ accepts D z ∧ tag U z = u := by
  have row (i) : matrixOf D U (tag U z) z (.inr (.inl i)) = rhs D U (tag U z) (.inr (.inl i)) ↔
      z (.inr i) = value (D.l i) z * value (D.r i) z := by
    rw [←mulAt z ok i]
    change z (.inr i) - (gate D U (tag U z) i).row z = (gate D U (tag U z) i).off ↔ _
    rw [sub_eq_iff_eq_add'];rfl
  have output : matrixOf D U (tag U z) z (.inr (.inr ())) = rhs D U (tag U z) (.inr (.inr ())) ↔
      value D.out z=1 := by
    change D.out.row z = 1 - D.out.off ↔ _;rw [eq_sub_iff_add_eq];rfl
  constructor
  · intro e;have t : tag U z = u := funext fun i => congrFun e (.inl i)
    subst u;exact ⟨⟨fun i => (row i).mp (congrFun e _), output.mp (congrFun e _)⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,rfl⟩;funext i
    rcases i with j|j|j
    · rfl
    · exact (row j).mpr (a j)
    · cases j;exact output.mpr b

private theorem kernelSize {Y : Type} [AddCommGroup Y] [Module F Y]
    (A : Trace n g →ₗ[F] Y) (b : Y) : Nat.card {z // A z=b} =
    if b∈A.range then 2^finrank F A.ker else (0:ℕ) := by
  split
  · next w =>
      obtain ⟨x,rfl⟩ := w
      let e : {z // A z=A x} ≃ A.ker := {
        toFun := fun z => ⟨z.val-x,by rw [LinearMap.mem_ker,map_sub,z.property,sub_self]⟩
        invFun := fun y => ⟨y.val+x,by rw [map_add,LinearMap.mem_ker.mp y.property,zero_add]⟩
        left_inv := by intro z;apply Subtype.ext;exact sub_add_cancel _ _
        right_inv := by intro y;apply Subtype.ext;exact add_sub_cancel_right _ _ }
      rw [Nat.card_congr e,Module.natCard_eq_pow_finrank (K:=F),Nat.card_eq_fintype_card,ZMod.card]
  · next no =>
      haveI : IsEmpty {z // A z=b} := ⟨fun z => no ⟨z.val,z.property⟩⟩
      simp

private theorem exactCount (ok : covers D U) : count D = byRank D U := by
  let Z := {z : Trace n g // accepts D z}
  let M := {x : Fin n → F // ∃ z, input z=x ∧ accepts D z}
  let f : Z → M := fun z => ⟨input z.val,z.val,rfl,z.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq;exact Subtype.ext (unique D _ _ x.property y.property (congrArg Subtype.val eq))
    · rintro ⟨x,z,e,h⟩;exact ⟨⟨z,h⟩,Subtype.ext e⟩
  let r := fun z : Z => tag U z.val
  haveI : Fintype Z := inferInstanceAs (Fintype {z : Trace n g // accepts D z})
  have e : count D = Fintype.card Z := (Nat.card_congr (Equiv.ofBijective f bij)).symm.trans Nat.card_eq_fintype_card
  rw [e,←Fintype.card_congr (Equiv.sigmaFiberEquiv r),Fintype.card_sigma]
  unfold byRank;apply sum_congr rfl;intro u _
  let h : {z : Z // r z = u} ≃ {z // matrixOf D U u z = rhs D U u} := {
    toFun := fun z => ⟨z.val.val,(linearize ok _ _).mpr ⟨z.val.property,z.property⟩⟩
    invFun := fun z => ⟨⟨z.val,((linearize ok _ _).mp z.property).1⟩,((linearize ok _ _).mp z.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Nat.card_eq_fintype_card.symm.trans ((Nat.card_congr h).trans (kernelSize _ _))

private theorem hard (l r : Fin g → Fin n) (h : ℕ) :
    (∃ U, covers (coordinate l r) U ∧ finrank F U ≤ h) ↔
    ∃ S : Finset (Fin n), S.card ≤ h ∧ ∀ i, l i ∈ S ∨ r i ∈ S := by
  have independent : LinearIndependent F (proj (n:=n) g) := by
    rw [Fintype.linearIndependent_iff]
    intro c eq i
    have point := DFunLike.congr_fun eq (Pi.single (Sum.inl i) (1:F) : Trace n g)
    simpa [LinearMap.sum_apply,LinearMap.smul_apply,proj,Pi.single_apply] using point
  have rank (S : Finset (Fin n)) : finrank F (Submodule.span F (Set.range (fun j : S => proj g j.val))) = S.card := by
    simpa [Function.comp_def] using finrank_span_eq_card (independent.comp (fun j : S => j.val) Subtype.val_injective)
  constructor
  · rintro ⟨W,c,b⟩
    let S := univ.filter (fun j : Fin n => proj g j ∈ W)
    have m (j) : j∈S ↔ proj g j ∈ W := by simp [S]
    refine ⟨S,?_,fun i => by rw [m,m];exact c i⟩
    rw [←rank S];apply le_trans _ b;apply Submodule.finrank_mono;apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩;exact (m _).mp j.property
  · rintro ⟨S,b,h⟩
    refine ⟨_,?_,(rank S).le.trans b⟩
    intro i
    have p (j) (e : j∈S) : proj g j ∈ Submodule.span F (Set.range (fun t : S => proj g t.val)) :=
      Submodule.subset_span ⟨⟨j,e⟩,rfl⟩
    exact (h i).imp (p _) (p _)

private theorem budget (h) : visits h + 1 = 2^(h+1) := by
  induction h with
  | zero => decide
  | succ h ih => rw [visits,pow_succ];omega
private theorem total (h) : (∑ j ∈ range (h+1), visits j)<2^(h+2) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [sum_range_succ,show h+1+2 = (h+2)+1 by omega,pow_succ _ (h+2)]
    have z : visits (h+1)+1 = 2^(h+2) := budget (h+1)
    exact lt_of_lt_of_le (Nat.add_lt_add_right ih _) (by rw [mul_two];exact Nat.add_le_add_left (by omega) _)
private theorem result : Result := by
  intro n g;refine ⟨?_,hard⟩
  intro D h
  obtain ⟨a,b⟩ := clean D h ⊥
  simp only [finrank_bot,Nat.zero_add] at b
  refine ⟨⟨a,by have := budget h;omega,total _⟩,⟨?_,?_⟩,?_⟩
  · intro e;obtain ⟨U,hU⟩ := List.exists_mem_of_ne_nil _ e;exact ⟨U,b U hU⟩
  · rintro ⟨W,hw,f⟩;exact find D W hw h _ bot_le (by simpa)
  · intro U hU;obtain ⟨e,f⟩ := b U hU
    exact ⟨e,f,by simp [F,ZMod.card],exactCount e⟩
end RankCover
end

theorem solution : RankCover.Result := by
  exact RankCover.result
