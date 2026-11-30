-- Prove2me | solution 1 for GL2QFT.Circuits.excOffer_unrank
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T03:52:36.646911+00:00
-- url     : https://prove2.me/submissions/3bc2c422-d2dd-4603-9b34-b2e71aef6fca

import Definitions.hex_4c.hex_34.Def_GL2QFT_Circuits_ExceptionalUnrank

/-! Bidirectional arithmetic indexing of all occupied exceptional orbits.
The characterization of fixed extension exponents adapts the accepted
GL2QFT.Circuits.canonMbr_Rfix_valid proof. -/
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open GL2QFT.Circuits.Exceptional.Offers
namespace ExceptionalParity
lemma root_carry (D : FieldData) (γ α : D.Lab) (h : 2*α=γ) :
    2*α.val = γ.val + (D.q-1)*(slot D α).toNat := by
  let m := D.q-1
  have hm : 0 < m := by dsimp [m]; have := D.one_lt_q; omega
  have hv : (2*α.val)%m = γ.val := by
    have ht : ((2*α.val:ℕ):D.Lab)=γ := by push_cast; simpa using h
    simpa only [ZMod.val_natCast] using congrArg ZMod.val ht
  have hl : α.val < m := ZMod.val_lt _
  change 2*α.val=γ.val+m*(decide (m≤2*α.val)).toNat
  by_cases hc : m≤2*α.val
  · rw [Nat.mod_eq_sub_mod hc,Nat.mod_eq_of_lt (by omega)] at hv
    simp [hc]; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv
    have hg : γ.val < m := ZMod.val_lt _
    simp [hc,hv,hg]

end ExceptionalParity
namespace OfferBounds
lemma count_bounds (D : FieldData) (hd : 2<D.q) :
    0<rankCount D ∧ rankCount D≤D.q-2 ∧ D.q/2≤rankCount D := by
  have h0 : D.q-2≠0 := by omega
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1<2) (D.q-2)
  rw [pow_succ] at h2
  simp only [rankCount,rankBits,Nat.log2_eq_log_two]
  exact ⟨by positivity,h1,by omega⟩

end OfferBounds
namespace OfferOrbit

lemma delta_val {n : ℕ} [NeZero n] (a x : ZMod n) :
    (x.val+n-a.val)%n=(x-a).val := by
  have ha := ZMod.val_lt a
  rw [← ZMod.val_natCast]
  congr 1; rw [Nat.cast_sub (by omega : a.val≤x.val+n)]
  simp

lemma rank_decodes (D : FieldData) {n : ℕ} [NeZero n] (a x y : ZMod n)
    (hs : x+y=2*a) (hxy : x≠y) (hle : (n-1)/2≤rankCount D) :
    let j := rankOf D n x.val a.val
    let d : ZMod n := ((j.val+1 : ℕ) : ZMod n)
    (x=a+d ∧ y=a-d) ∨ (x=a-d ∧ y=a+d) := by
  let e := x-a
  have hx : x=a+e := by dsimp [e]; ring
  have hy : y=a-e := by dsimp [e]; linear_combination hs
  have hneq : e≠-e := by intro h; apply hxy; rw [hx,hy,sub_eq_add_neg]; exact congrArg (a+·) h
  have he0 : e≠0 := by intro h; apply hneq; simp [h]
  haveI : NeZero e := ⟨he0⟩
  have ht := ZMod.val_lt e
  have ht' := ZMod.val_lt (-e)
  have hp := ZMod.val_pos.mpr he0
  have hp' := ZMod.val_pos.mpr (neg_ne_zero.mpr he0)
  have he := ZMod.val_neg_of_ne_zero e
  have hd := (ZMod.val_injective n).ne hneq
  let d := min e.val (-e).val
  have hdpos : 0<d := lt_min hp hp'
  have hdlt : 2*d<n := by dsimp [d]; omega
  have hr : (rankOf D n x.val a.val).val+1=d := by
    have hmod : (d-1)%rankCount D=d-1 := Nat.mod_eq_of_lt (by omega)
    simp only [rankOf,delta_val,show a-x= -e by dsimp [e]; ring]
    change (d-1)%rankCount D+1=d
    omega
  dsimp only
  rw [hr]
  rcases le_total e.val (-e).val with h|h
  · have heq : (d:ZMod n)=e := by simp [d,min_eq_left h]
    exact Or.inl (by rw [heq]; exact ⟨hx,hy⟩)
  · have heq : (d:ZMod n) = -e := by simp [d,min_eq_right h]
    apply Or.inr; rw [heq]
    exact ⟨by simpa using hx,by simpa only [sub_eq_add_neg] using hy⟩

lemma rank_pair_inj (D : FieldData) {n : ℕ} [NeZero n] (a x y u v : ZMod n)
    (hxy : x+y=2*a) (huv : u+v=2*a) (hn : x≠y) (hm : u≠v)
    (hL : (n-1)/2≤rankCount D) (hr : rankOf D n x.val a.val=rankOf D n u.val a.val) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have h1 := rank_decodes D a x y hxy hn hL
  have h2 := rank_decodes D a u v huv hm hL
  dsimp only at h1 h2
  rw [hr] at h1
  rcases h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h2 with ⟨h,k⟩|⟨h,k⟩ <;> grind

lemma ext_modulus (D : FieldData) : D.q^2-1=(D.q-1)*(D.q+1) := by
  have h := D.one_lt_q
  zify [show 1≤D.q by omega, show 1≤D.q^2 by nlinarith]; ring

abbrev Fiber (D : FieldData) := ZMod (D.q+1)
def coord (D : FieldData) (k : D.Lab2) : Fiber D := ((k.val/(D.q-1):ℕ):Fiber D)
def center (D : FieldData) (α : D.Lab) : Fiber D := ((α.val+(slot D α).toNat:ℕ):Fiber D)
def frob (D : FieldData) (k : D.Lab2) := (D.q:D.Lab2)*k

lemma coord_val (D : FieldData) (k : D.Lab2) : (coord D k).val=k.val/(D.q-1) := by
  have h := ZMod.val_lt k
  have ht : k.val/(D.q-1) < D.q+1 := by
    apply Nat.div_lt_of_lt_mul; simpa [ext_modulus D,Nat.mul_comm] using h
  simp [coord,ZMod.val_natCast,Nat.mod_eq_of_lt ht]

lemma center_val (D : FieldData) (α : D.Lab) : (center D α).val=α.val+(slot D α).toNat := by
  have h := ZMod.val_lt α
  change α.val<D.q-1 at h
  have ht : α.val+(slot D α).toNat<D.q+1 := by cases slot D α <;> simp <;> omega
  simp only [center,ZMod.val_natCast,Nat.mod_eq_of_lt ht]

lemma fiber_value (D : FieldData) (γ : D.Lab) (k : D.Lab2) (hk : D.restrLab k=γ) :
    k.val=γ.val+(D.q-1)*(coord D k).val := by
  have hr : k.val%(D.q-1)=γ.val := by
    simpa only [FieldData.restrLab,ZMod.val_natCast] using congrArg ZMod.val hk
  rw [coord_val,←hr]; exact (Nat.mod_add_div _ _).symm

lemma frob_value (D : FieldData) (γ : D.Lab) (k : D.Lab2) (hk : D.restrLab k=γ) :
    (frob D k).val=γ.val+(D.q-1)*((γ.val+D.q*(coord D k).val)%(D.q+1)) := by
  let m := D.q-1
  let n := D.q+1
  let t := (coord D k).val
  let j := γ.val+D.q*t
  have hg : γ.val < m := ZMod.val_lt γ
  have hm : 0 < m := by dsimp [m]; have := D.one_lt_q; omega
  have hn : 0<n := by dsimp [n]; omega
  have ht : j%n<n := Nat.mod_lt _ hn
  have hN := ext_modulus D
  have ha : γ.val+m*(j%n) < m*n := by
    have he := Nat.mul_le_mul_left m (show j%n+1≤n by omega)
    rw [Nat.mul_add,Nat.mul_one] at he; omega
  have hq : D.q=m+1 := by dsimp [m]; omega
  have heq : D.q*k.val=γ.val+m*j := by
    rw [fiber_value D γ k hk]; change D.q*(γ.val+m*t)=γ.val+m*(γ.val+D.q*t)
    have H := congrArg (fun x : ℕ => x*γ.val) hq
    nlinarith only [H]
  have hmod : γ.val+m*(j%n) ≡ D.q*k.val [MOD m*n] := by
    rw [heq]; exact ((Nat.mod_modEq j n).mul_left' m).add_left γ.val
  change ((D.q:D.Lab2)*k).val=γ.val+m*(j%n)
  rw [ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod]
  calc (D.q*k.val)%(D.q^2-1) = (D.q*k.val)%(m*n) := congrArg (fun M => (D.q*k.val)%M) hN
       _ = _ := Eq.trans hmod.symm (Nat.mod_eq_of_lt ha)

end OfferOrbit

open OfferOrbit
namespace OfferRank
lemma lab2_fixed_iff_dvd (D : FieldData) (hq : 2 < D.q) (k : D.Lab2) :
    (D.q : D.Lab2) * k = k ↔ D.q + 1 ∣ k.val := by
  have hq1 : 1 ≤ D.q := by omega
  have hsub : ((D.q - 1 : ℕ) : D.Lab2) * k = (D.q : D.Lab2) * k - k := by
    rw [Nat.cast_sub hq1, Nat.cast_one, sub_mul, one_mul]
  constructor
  · intro heq
    have h0 : ((D.q - 1 : ℕ) : D.Lab2) * k = 0 := by rw [hsub, heq, sub_self]
    rw [← ZMod.natCast_zmod_val k, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
    conv_lhs at h0 => rw [ext_modulus D]
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < D.q - 1)).mp h0
  · rintro ⟨m, hm⟩
    rw [← sub_eq_zero, ← hsub, ← ZMod.natCast_zmod_val k, hm, ← Nat.cast_mul,
      show (D.q - 1) * ((D.q + 1) * m) = (D.q ^ 2 - 1) * m by rw [ext_modulus D]; ring,
      ZMod.natCast_eq_zero_iff]
    exact ⟨m, rfl⟩

lemma coord_inj (D : FieldData) {γ : D.Lab} {x y : D.Lab2} (hx : D.restrLab x=γ)
    (hy : D.restrLab y=γ) (he : coord D x=coord D y) : x=y := by
  apply ZMod.val_injective; rw [fiber_value D γ x hx,fiber_value D γ y hy,he]

lemma frob_restr (D : FieldData) (γ : D.Lab) (k : D.Lab2) (hk : D.restrLab k=γ) :
    D.restrLab (frob D k)=γ := by
  apply ZMod.val_injective
  have hg : γ.val<D.q-1 := ZMod.val_lt γ
  simp [FieldData.restrLab,ZMod.val_natCast,frob_value D γ k hk,Nat.mod_eq_of_lt hg]

lemma coord_frob (D : FieldData) (γ : D.Lab) (k : D.Lab2) (hk : D.restrLab k=γ) :
    coord D k+coord D (frob D k)=(γ.val : Fiber D) := by
  have hq : (D.q:Fiber D) + 1=0 := by
    rw [← Nat.cast_one (R := Fiber D),← Nat.cast_add]; exact ZMod.natCast_self _
  have hn : (D.q:Fiber D) = -1 := by linear_combination hq
  have hh : ((frob D k).val/(D.q-1))=(γ.val+D.q*(coord D k).val)%(D.q+1) := by
    rw [frob_value D γ k hk,Nat.add_mul_div_left _ _ (by have := D.one_lt_q; omega),
      Nat.div_eq_of_lt (ZMod.val_lt γ),zero_add]
  change coord D k+(((frob D k).val/(D.q-1):ℕ):Fiber D)=_
  rw [hh,ZMod.natCast_mod]; push_cast; rw [hn,ZMod.natCast_zmod_val]; ring

lemma twice_center (D : FieldData) (γ α : D.Lab) (ha : 2*α=γ) :
    2*center D α=(γ.val:Fiber D) := by
  have hcarry := ExceptionalParity.root_carry D γ α ha
  have hrel : 2*(α.val+(slot D α).toNat)=γ.val+(D.q+1)*(slot D α).toNat := by
    have hq : D.q-1+2=D.q+1 := by have := D.one_lt_q; omega
    rw [←hq,Nat.add_mul]; omega
  have he := congrArg (fun x : ℕ => (x:Fiber D)) hrel
  change 2*((α.val+(slot D α).toNat:ℕ):Fiber D)=_
  calc _ = ((2*(α.val+(slot D α).toNat):ℕ):Fiber D) := by rw [Nat.cast_mul,Nat.cast_ofNat]
       _ = _ := he
       _ = _ := by rw [Nat.cast_add,Nat.cast_mul,show ((D.q+1:ℕ):Fiber D)=0 from ZMod.natCast_self _,zero_mul,add_zero]

end OfferRank
open OfferRank
namespace OfferUnrank

lemma second_root (D : FieldData) (γ α δ : D.Lab) (ha : 2*α=γ) (hδ : 2*δ=γ)
    (hne : δ≠α) : δ=α+(((D.q-1)/2:ℕ):D.Lab) := by
  let e := δ-α
  have he : e≠0 := sub_ne_zero.mpr hne
  have hh : 2*e=0 := by dsimp [e]; linear_combination hδ-ha
  have hmod : (2*e.val)%(D.q-1)=0 := by
    have h : ((2*e.val:ℕ):D.Lab)=0 := by push_cast; simpa using hh
    simpa only [ZMod.val_natCast,ZMod.val_zero] using congrArg ZMod.val h
  have hu : e.val<D.q-1 := ZMod.val_lt e
  have hp := ZMod.val_pos.mpr he
  have hbig : D.q-1≤2*e.val := by
    by_contra hn; rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
  rw [Nat.mod_eq_sub_mod hbig,Nat.mod_eq_of_lt (by omega)] at hmod
  have hv : (D.q-1)/2=e.val := by omega
  rw [hv,ZMod.natCast_zmod_val]; dsimp [e]; ring

lemma lift_coord (D : FieldData) (γ : D.Lab) (k : D.Lab2) (hk : D.restrLab k=γ) :
    liftFibre D γ (coord D k)=k := by
  unfold liftFibre; rw [←fiber_value D γ k hk,ZMod.natCast_zmod_val]

lemma ps_reads (D : FieldData) (p : {t : D.Lab × D.Lab // t.1.val<t.2.val}) :
    principalRow D p.1.1 p.1.2=some (.inl (.inr (.inr (.inl p)))) ∧
    principalRow D p.1.2 p.1.1=some (.inl (.inr (.inr (.inl p)))) := by
  obtain ⟨⟨x,y⟩,h⟩ := p
  change x.val<y.val at h
  simp [principalRow,h,not_lt_of_ge h.le]

lemma cusp_reads (D : FieldData) (k : {x : D.Lab2 // D.IsCuspLabel x}) :
    cuspRow D k.val (frob D k.val)=some (.inl (.inr (.inr (.inr k)))) ∧
    cuspRow D (frob D k.val) k.val=some (.inl (.inr (.inr (.inr k)))) := by
  have h : k.val.val≤(frob D k.val).val := k.2.2
  by_cases he : (frob D k.val).val≤k.val.val
  · have hh := ZMod.val_injective _ (le_antisymm he h)
    simp [cuspRow,hh,k.2]
  · simp [cuspRow,h,he,k.2]

lemma ps_raw (D : FieldData) (hd : 2<D.q) (γ α : D.Lab) (ha : 2*α=γ)
    (p : {t : D.Lab × D.Lab // t.1.val<t.2.val}) (hp : p.1.1+p.1.2=γ) :
    rawUnrank D γ α (.inr (.inr (.inl (rankOf D (D.q-1) p.1.1.val α.val)))) =
      some (.inl (.inr (.inr (.inl p)))) := by
  have hne : p.1.1≠p.1.2 := fun h => (ne_of_lt p.2) (congrArg ZMod.val h)
  have hL := (OfferBounds.count_bounds D hd).2.2
  have h := rank_decodes D α p.1.1 p.1.2 (hp.trans ha.symm) hne (by omega)
  dsimp only at h
  simp only [rawUnrank]
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [←h1,←h2]; exact (ps_reads D p).1
  · rw [←h1,←h2]; exact (ps_reads D p).2

lemma cusp_raw (D : FieldData) (hd : 2<D.q) (γ α : D.Lab) (ha : 2*α=γ)
    (k : {x : D.Lab2 // D.IsCuspLabel x}) (hk : D.restrLab k.val=γ) :
    rawUnrank D γ α (.inr (.inr (.inr (rankOf D (D.q+1) (k.val.val/(D.q-1))
      (α.val+(slot D α).toNat))))) = some (.inl (.inr (.inr (.inr k)))) := by
  have hfk := frob_restr D γ k.val hk
  have hn : coord D k.val≠coord D (frob D k.val) := by
    intro h
    have he := (coord_inj D hk hfk h).symm
    have hx : (D.q+1)∣k.val.val := (OfferRank.lab2_fixed_iff_dvd D hd k.val).mp he
    exact k.2.1 hx
  have hL := (OfferBounds.count_bounds D hd).2.2
  have h := rank_decodes D (center D α) (coord D k.val) (coord D (frob D k.val))
    ((coord_frob D γ k.val hk).trans (twice_center D γ α ha).symm) hn (by omega)
  dsimp only at h
  rw [coord_val,center_val] at h
  simp only [rawUnrank]
  change cuspRow D (liftFibre D γ (center D α+_)) (liftFibre D γ (center D α-_))=_
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [←h1,←h2,lift_coord D γ k.val hk,lift_coord D γ _ hfk]; exact (cusp_reads D k).1
  · rw [←h1,←h2,lift_coord D γ k.val hk,lift_coord D γ _ hfk]; exact (cusp_reads D k).2

theorem inverse (D : FieldData) (hd : 2<D.q) (γ α : D.Lab) (ha : 2*α=γ)
    (o : Out D) (j : Channel D) : unrank D γ α j=some o ↔ sourceFor D γ α o=some j := by
  constructor
  · intro h
    cases hr : rawUnrank D γ α j with
    | none => simp [unrank,hr] at h
    | some p =>
      by_cases he : sourceFor D γ α p=some j
      · have hpo : p=o := by simpa [unrank,hr,Option.filter,he] using h
        simpa [←hpo] using he
      · simp [unrank,hr,Option.filter,he] at h
  · intro h
    have he : rawUnrank D γ α j=some o := by
      rcases o with (δ|δ|p|k)|μ
      · by_cases hh : δ=α
        · subst δ; simp [sourceFor] at h; subst j
          rfl
        · simp [sourceFor,hh] at h
      · by_cases hr : 2*δ=γ
        · simp only [sourceFor,if_pos hr,Option.some.injEq] at h; subst j
          by_cases hh : δ=α
          · simp [rawUnrank,hh]
          · simp [rawUnrank,hh,←second_root D γ α δ ha hr hh]
        · simp [sourceFor,hr] at h
      · by_cases hr : p.1.1+p.1.2=γ
        · simp only [sourceFor,if_pos hr,Option.some.injEq] at h; subst j
          exact ps_raw D hd γ α ha p hr
        · simp [sourceFor,hr] at h
      · by_cases hr : D.restrLab k.val=γ
        · simp only [sourceFor,if_pos hr,Option.some.injEq] at h; subst j
          exact cusp_raw D hd γ α ha k hr
        · simp [sourceFor,hr] at h
      · simp [sourceFor] at h
    simp [unrank,he,Option.filter,h]

end OfferUnrank

end
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
theorem solution  (D : FieldData) (hd : 2<D.q) (γ α : D.Lab) (ha : 2*α=γ)
    (o : Out D) (j : Offers.Channel D) :
    Offers.unrank D γ α j=some o ↔ Offers.sourceFor D γ α o=some j := OfferUnrank.inverse D hd γ α ha o j
