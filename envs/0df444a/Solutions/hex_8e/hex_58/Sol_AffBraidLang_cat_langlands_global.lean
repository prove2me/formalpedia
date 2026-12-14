-- Prove2me | solution 1 for AffBraidLang.cat_langlands_global
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T10:49:06.639294+00:00
-- url     : https://prove2.me/submissions/295aa57a-bfe9-4c52-a86b-af4978fd520d

import Definitions.hex_65.hex_9e.Def_AffBraidLang_ll

open AffBraidLang

namespace P2M_8e5830b1

/-! ### A permutation representation of `AffBraid 2 ≅ B₃` on five points -/

def τ0 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 3 4
def τ1 : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 3 4

def τ : Fin 2 → Equiv.Perm (Fin 5) := fun i => if i = 0 then τ0 else τ1

theorem braid : τ0 * τ1 * τ0 = τ1 * τ0 * τ1 := by decide

theorem rels_le : Subgroup.normalClosure (affBraidRels 2) ≤ (FreeGroup.lift τ).ker := by
  apply Subgroup.normalClosure_le_normal
  intro r hr
  rcases hr with ⟨i, rfl⟩ | ⟨i, j, hji, hjii, rfl⟩
  · rw [SetLike.mem_coe, MonoidHom.mem_ker]
    fin_cases i
    · have h1 : ((0 : Fin 2) + 1) = 1 := by decide
      simp only [braidRel, map_mul, map_inv, FreeGroup.lift_apply_of, Fin.zero_eta, h1]
      rw [mul_inv_eq_one]
      simpa [τ] using braid
    · have h1 : ((1 : Fin 2) + 1) = 0 := by decide
      simp only [braidRel, map_mul, map_inv, FreeGroup.lift_apply_of, Fin.mk_one, h1]
      rw [mul_inv_eq_one]
      simpa [τ] using braid.symm
  · exfalso
    revert hji hjii
    revert i j
    decide

def φ : AffBraid 2 →* Equiv.Perm (Fin 5) :=
  QuotientGroup.lift (Subgroup.normalClosure (affBraidRels 2)) (FreeGroup.lift τ) rels_le

theorem φ_gen (i : Fin 2) : φ (gen 2 i) = τ i := by
  simp [φ, gen]

def S : Finset (Equiv.Perm (Fin 5)) := {1, τ0, τ1, τ0 * τ1, τ1 * τ0, τ0 * τ1 * τ0}

theorem S_mul : ∀ σ ∈ S, ∀ ν ∈ S, σ * ν ∈ S := by
  simp only [S, Finset.mem_insert, Finset.mem_singleton]
  rintro σ (rfl|rfl|rfl|rfl|rfl|rfl) ν (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem S_inv : ∀ σ ∈ S, σ⁻¹ ∈ S := by
  simp only [S, Finset.mem_insert, Finset.mem_singleton]
  rintro σ (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem S_fix : ∀ σ ∈ S, ∃ u : Fin 5, σ u = u := by
  simp only [S, Finset.mem_insert, Finset.mem_singleton]
  rintro σ (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨1, by decide⟩

theorem moves : ∀ v : Fin 5, τ0 v ≠ v ∨ τ1 v ≠ v := by decide

theorem φ_mem (b : AffBraid 2) : φ b ∈ S := by
  have hb : b ∈ Subgroup.closure (Set.range (gen 2)) := by rw [gen_closure]; trivial
  induction hb using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [φ_gen]
    fin_cases i <;> simp [τ, S]
  | one => rw [map_one]; simp [S]
  | mul a b _ _ ha hb => rw [map_mul]; exact S_mul _ ha _ hb
  | inv a _ ha => rw [map_inv]; exact S_inv _ ha

theorem φ_fix (b : AffBraid 2) : ∃ u : Fin 5, φ b u = u := S_fix _ (φ_mem b)

/-! ### The two rings and the two actions -/

abbrev W := ℕ × Fin 5
abbrev AK := W → ZMod 2
abbrev GK := Option W → ZMod 2

def rA (σ : Equiv.Perm (Fin 5)) : MulAut AK where
  toFun f := fun w => f (w.1, σ.symm w.2)
  invFun f := fun w => f (w.1, σ w.2)
  left_inv f := by funext w; simp
  right_inv f := by funext w; simp
  map_mul' f g := rfl

def oMap (σ : Equiv.Perm (Fin 5)) (o : Option W) : Option W := o.map (fun w => (w.1, σ w.2))

def rG (σ : Equiv.Perm (Fin 5)) : MulAut GK where
  toFun f := fun o => f (oMap σ.symm o)
  invFun f := fun o => f (oMap σ o)
  left_inv f := by funext o; cases o <;> simp [oMap]
  right_inv f := by funext o; cases o <;> simp [oMap]
  map_mul' f g := rfl

def rhoA : AffBraid 2 →* MulAut AK where
  toFun b := rA (φ b)
  map_one' := by ext f w; rfl
  map_mul' a b := by ext f w; simp [rA, map_mul, Equiv.Perm.mul_def]

def rhoG : AffBraid 2 →* MulAut GK where
  toFun b := rG (φ b)
  map_one' := by ext f o; cases o <;> rfl
  map_mul' a b := by ext f o; cases o <;> simp [rG, oMap, map_mul, Equiv.Perm.mul_def]

def piMap : W → Option W
  | (0, _) => none
  | (k + 1, v) => some (k, v)

def param : GK →+* AK where
  toFun f := fun w => f (piMap w)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def setup : LanglandsCatSetup 2 AK GK := ⟨rhoA, rhoG, param⟩

/-! ### Hilbert-hotel bijections giving the local intertwiners -/

def hh (u : Fin 5) (w : W) : Option W :=
  if w.2 = u then (match w.1 with | 0 => none | k + 1 => some (k, u)) else some w

def hhInv (u : Fin 5) : Option W → W
  | none => (0, u)
  | some w => if w.2 = u then (w.1 + 1, u) else w

theorem hh_hhInv (u : Fin 5) (o : Option W) : hh u (hhInv u o) = o := by
  cases o with
  | none => simp [hh, hhInv]
  | some w =>
    obtain ⟨k, v⟩ := w
    by_cases hv : v = u
    · subst hv; simp [hh, hhInv]
    · simp [hh, hhInv, hv]

theorem hhInv_hh (u : Fin 5) (w : W) : hhInv u (hh u w) = w := by
  obtain ⟨k, v⟩ := w
  by_cases hv : v = u
  · subst hv; cases k <;> simp [hh, hhInv]
  · simp [hh, hhInv, hv]

def cRing (u : Fin 5) : GK ≃+* AK where
  toFun f := fun w => f (hh u w)
  invFun f := fun o => f (hhInv u o)
  left_inv f := by funext o; simp [hh_hhInv]
  right_inv f := by funext w; simp [hhInv_hh]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem hh_equivariant (u : Fin 5) (σ : Equiv.Perm (Fin 5)) (hσ : σ u = u) (w : W) :
    oMap σ (hh u w) = hh u (w.1, σ w.2) := by
  obtain ⟨k, v⟩ := w
  by_cases hv : v = u
  · subst hv; cases k <;> simp [hh, oMap, hσ]
  · have hσv : σ v ≠ u := fun h => hv (σ.injective (h.trans hσ.symm))
    simp [hh, oMap, hv, hσv]

theorem local_ok (b : AffBraid 2) : ∃ c : GK ≃+* AK,
    ∀ y, c (rhoG b y) = rhoA b (c y) := by
  obtain ⟨u, hu⟩ := φ_fix b
  have hu' : (φ b).symm u = u := by rw [Equiv.symm_apply_eq]; exact hu.symm
  refine ⟨cRing u, fun y => ?_⟩
  funext w
  show y (oMap (φ b).symm (hh u w)) = y (hh u (w.1, (φ b).symm w.2))
  rw [hh_equivariant u _ hu' w]

/-! ### No global intertwiner -/

theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem no_global (Φ : GK ≃+* AK) (hΦ : ∀ b y, Φ (rhoG b y) = rhoA b (Φ y)) : False := by
  classical
  let e : GK := fun o => if o = none then 1 else 0
  have he_fix : ∀ b, rhoG b e = e := by
    intro b; funext o; cases o <;> simp [rhoG, rG, oMap, e]
  have he_ne : e ≠ 0 := by
    intro h; have := congrFun h none; simp [e] at this
  have he_atom : ∀ g : GK, e * g = 0 ∨ e * g = e := by
    intro g
    rcases zmod2_cases (g none) with h | h
    · left; funext o; cases o <;> simp [e, h]
    · right; funext o; cases o <;> simp [e, h]
  have he'_fix : ∀ b, rhoA b (Φ e) = Φ e := by
    intro b; rw [← hΦ, he_fix]
  have he'_ne : Φ e ≠ 0 := by
    intro h; apply he_ne; apply Φ.injective; rw [map_zero]; exact h
  have he'_atom : ∀ f : AK, Φ e * f = 0 ∨ Φ e * f = Φ e := by
    intro f
    rcases he_atom (Φ.symm f) with h | h
    · left; have := congrArg Φ h; rwa [map_mul, map_zero, RingEquiv.apply_symm_apply] at this
    · right; have := congrArg Φ h; rwa [map_mul, RingEquiv.apply_symm_apply] at this
  obtain ⟨w, hw⟩ : ∃ w, Φ e w ≠ 0 := by
    by_contra hcon
    apply he'_ne
    funext w
    by_contra hw
    exact hcon ⟨w, hw⟩
  have hw1 : Φ e w = 1 := (zmod2_cases _).resolve_left hw
  obtain ⟨k, v⟩ := w
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, τ i v ≠ v := by
    rcases moves v with h | h
    · exact ⟨0, by simpa [τ] using h⟩
    · exact ⟨1, by simpa [τ] using h⟩
  have hfix := congrFun (he'_fix (gen 2 i)) (k, τ i v)
  have hfix' : Φ e (k, v) = Φ e (k, τ i v) := by
    rw [← hfix]
    show _ = Φ e (k, (φ (gen 2 i)).symm (τ i v))
    rw [φ_gen, Equiv.symm_apply_apply]
  let f : AK := fun w' => if w' = (k, v) then 1 else 0
  rcases he'_atom f with h | h
  · have := congrFun h (k, v)
    simp [f, hw1] at this
  · have := congrFun h (k, τ i v)
    have hne : ((k, τ i v) : W) ≠ (k, v) := by
      intro h'; apply hi; exact (Prod.mk.inj h').2
    simp only [Pi.mul_apply, f, if_neg hne, mul_zero] at this
    rw [← hfix', hw1] at this
    exact zero_ne_one this

end P2M_8e5830b1

open P2M_8e5830b1 in
theorem solution : ¬ (∀ (n : ℕ) [NeZero n] {AutK GalK : Type} [Ring AutK] [Ring GalK]
    (S : LanglandsCatSetup n AutK GalK)
    (hRA : IsRingAction S.rhoAut ∧ IsRingAction S.rhoGal)
    (hND : Nontrivial AutK ∧ Nontrivial GalK)
    (hParam : Function.Injective S.param)
    (hParamCompat : ∀ (b : AffBraid n) (y : GalK),
      S.param (S.rhoGal b y) = S.rhoAut b (S.param y))
    (hAct : ∃ b : AffBraid n, ∃ x : AutK, S.rhoAut b x ≠ x)
    (hLocal : ∀ b : AffBraid n, ∃ c : GalK ≃+* AutK,
      ∀ y, c (S.rhoGal b y) = S.rhoAut b (c y)),
    ∃ Φ : GalK ≃+* AutK,
      ∀ b : AffBraid n, ∀ y, Φ (S.rhoGal b y) = S.rhoAut b (Φ y)) := by
  intro h
  have hRA : IsRingAction setup.rhoAut ∧ IsRingAction setup.rhoGal :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hND : Nontrivial AK ∧ Nontrivial GK := ⟨inferInstance, inferInstance⟩
  have hParam : Function.Injective setup.param := by
    intro f g hfg
    funext o
    cases o with
    | none => exact congrFun hfg (0, 0)
    | some w => exact congrFun hfg (w.1 + 1, w.2)
  have hParamCompat : ∀ (b : AffBraid 2) (y : GK),
      setup.param (setup.rhoGal b y) = setup.rhoAut b (setup.param y) := by
    intro b y
    funext w
    obtain ⟨k, v⟩ := w
    cases k <;> rfl
  have hAct : ∃ b : AffBraid 2, ∃ x : AK, setup.rhoAut b x ≠ x := by
    classical
    refine ⟨gen 2 0, fun w => if w = (0, 0) then 1 else 0, fun hx => ?_⟩
    have := congrFun hx (0, 1)
    change (if ((0, (φ (gen 2 0)).symm 1) : W) = (0, 0) then (1 : ZMod 2) else 0) =
      (if ((0, 1) : W) = (0, 0) then 1 else 0) at this
    rw [φ_gen] at this
    revert this
    decide
  obtain ⟨Φ, hΦ⟩ := h 2 setup hRA hND hParam hParamCompat hAct local_ok
  exact no_global Φ hΦ

