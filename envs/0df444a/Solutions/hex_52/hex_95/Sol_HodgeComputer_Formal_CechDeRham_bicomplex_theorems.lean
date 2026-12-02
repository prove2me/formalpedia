-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.bicomplex_theorems
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:56:44.323098+00:00
-- url     : https://prove2.me/submissions/6c08d6b9-c185-4566-a945-bc6e87cf002c

import Definitions.hex_08.hex_6a.Def_HodgeComputerFormal_CechDeRham_Bicomplex

set_option autoImplicit false

noncomputable section

universe u v

namespace HodgeComputer.CechDeRham

namespace KBicomplex

variable {K : Type u} [CommRing K]

lemma totTransposeMap_isQuasiIso (B : KBicomplex.{u, v} K) :
    B.totTransposeMap.IsQuasiIso := fun n => by
  have hL : ∀ x : B.tot.H n, B.transpose.totTransposeMap.mapH n (B.totTransposeMap.mapH n x) = x := by
    intro x
    have h1 := LinearMap.congr_fun
      (KChainMap.mapH_comp B.transpose.totTransposeMap B.totTransposeMap n).symm x
    have h2 : ((B.transpose.totTransposeMap).comp B.totTransposeMap : KChainMap B.tot B.tot).mapH n x =
        (KChainMap.id B.tot).mapH n x := by
      rw [B.totTransposeMap_comp_self]
      rfl
    rw [KChainMap.mapH_id] at h2
    exact h1.trans h2
  have hR : ∀ y : B.transpose.tot.H n,
      B.totTransposeMap.mapH n (B.transpose.totTransposeMap.mapH n y) = y := by
    intro y
    have h1 := LinearMap.congr_fun
      (KChainMap.mapH_comp B.transpose.transpose.totTransposeMap B.transpose.totTransposeMap n).symm y
    have h2 : ((B.transpose.transpose.totTransposeMap).comp B.transpose.totTransposeMap :
        KChainMap B.transpose.tot B.transpose.tot).mapH n y =
        (KChainMap.id B.transpose.tot).mapH n y := by
      rw [B.transpose.totTransposeMap_comp_self]
      rfl
    rw [KChainMap.mapH_id] at h2
    exact h1.trans h2
  exact ⟨Function.LeftInverse.injective hL, Function.RightInverse.surjective hR⟩

section AcyclicColumnsProof

variable (B : KBicomplex.{u, v} K)
variable (A : ℕ → Type v) [∀ p, AddCommGroup (A p)] [∀ p, Module K (A p)]
variable (dA : ∀ p, A p →ₗ[K] A (p + 1)) (hdA : ∀ p, (dA (p + 1)).comp (dA p) = 0)
variable (ε : ∀ p, A p →ₗ[K] B.obj p 0)
variable (hεH : ∀ p, (B.dH p 0).comp (ε p) = (ε (p + 1)).comp (dA p))
variable (hεV : ∀ p, (B.dV p 0).comp (ε p) = 0)

/-- Single-slot element of `B.totObj n` supported at `(p₀, q₀)` with `p₀ + q₀ = n`. -/
def totSingle {n p₀ q₀ : ℕ} (_h₀ : p₀ + q₀ = n) (v : B.obj p₀ q₀) : B.totObj n :=
  fun p q _ =>
    if hp : p = p₀ then
      if hq : q = q₀ then hp ▸ hq ▸ v else 0
    else 0

lemma totSingle_self {n p₀ q₀ : ℕ} (h₀ : p₀ + q₀ = n) (v : B.obj p₀ q₀) :
    B.totSingle h₀ v p₀ q₀ ⟨h₀⟩ = v := by
  simp [totSingle]

lemma totSingle_ne_p {n p₀ q₀ p q : ℕ} (h₀ : p₀ + q₀ = n) (v : B.obj p₀ q₀)
    (h : PLift (p + q = n)) (hne : p ≠ p₀) :
    B.totSingle h₀ v p q h = 0 := by
  simp [totSingle, hne]

lemma totD_totSingle_lt {n p₀ q₀ p q : ℕ} (h₀ : p₀ + q₀ = n) (v : B.obj p₀ q₀)
    (h : PLift (p + q = n + 1)) (hlt : p < p₀) :
    B.totD n (B.totSingle h₀ v) p q h = 0 := by
  have hd := h.down
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q' =>
      rw [totD_zero_succ, totSingle_ne_p _ _ _ _ (by omega), map_zero]
  | succ p' =>
    cases q with
    | zero =>
      rw [totD_succ_zero, totSingle_ne_p _ _ _ _ (by omega), map_zero]
    | succ q' =>
      rw [totD_succ_succ, totSingle_ne_p _ _ _ _ (by omega), totSingle_ne_p _ _ _ _ (by omega),
          map_zero, map_zero, smul_zero, add_zero]

lemma totD_totSingle_self {n p₀ q₀ : ℕ} (h₀ : p₀ + q₀ = n) (v : B.obj p₀ q₀) :
    B.totD n (B.totSingle h₀ v) p₀ (q₀ + 1) ⟨by omega⟩ = (-1 : ℤ) ^ p₀ • B.dV p₀ q₀ v := by
  cases p₀ with
  | zero =>
    rw [totD_zero_succ, totSingle_self, pow_zero, one_smul]
  | succ p' =>
    rw [totD_succ_succ, totSingle_ne_p _ _ _ _ (by omega), totSingle_self, map_zero, zero_add]

/-- Staircase reduction: if every column is exact in vertical degrees `> 0`, then any `x : totObj (m + 1)`
whose total differential vanishes in horizontal degrees `< m + 1` can be modified by `totD m w` to
vanish in all horizontal degrees `< m + 1` (i.e. supported solely at `(m + 1, 0)`). -/
lemma staircase_push_succ
    (hVexact : ∀ p q (y : B.obj p (q + 1)), B.dV p (q + 1) y = 0 →
      ∃ z : B.obj p q, B.dV p q z = y)
    (m : ℕ) :
    ∀ d : ℕ, d ≤ m + 1 → ∀ x : B.totObj (m + 1),
      (∀ p q h, p < m + 1 → B.totD (m + 1) x p q h = 0) →
      (∀ p q h, p < m + 1 - d → x p q h = 0) →
      ∃ w : B.totObj m,
        ∀ p q h, p < m + 1 → (x - B.totD m w) p q h = 0 := by
  intro d
  induction d with
  | zero =>
    intro _ x _ hx
    exact ⟨0, fun p q h hp => by simpa using hx p q h hp⟩
  | succ d' ih =>
    intro hd x hdx hx
    have hdp_aux : ∀ (p q : ℕ) (hpq : p + (q + 1) = m + 1), p = m + 1 - (d' + 1) →
        B.dV p (q + 1) (x p (q + 1) ⟨hpq⟩) = 0 := by
      intro p q hpq hp_eq
      have hdp : B.totD (m + 1) x p (q + 2) ⟨by omega⟩ = 0 := hdx p (q + 2) ⟨by omega⟩ (by omega)
      cases p with
      | zero =>
        rw [totD_zero_succ] at hdp
        exact hdp
      | succ p' =>
        rw [totD_succ_succ] at hdp
        rw [hx p' (q + 2) ⟨by omega⟩ (by omega), map_zero, zero_add] at hdp
        have hneg := congrArg (fun u => (-1 : ℤ) ^ (p' + 1) • u) hdp
        simpa [smul_smul, ← pow_add, ← two_mul, pow_mul] using hneg
    set p := m + 1 - (d' + 1)
    set q := m - p
    have hpq : p + (q + 1) = m + 1 := by omega
    have hdV0 : B.dV p (q + 1) (x p (q + 1) ⟨hpq⟩) = 0 := hdp_aux p q hpq rfl
    obtain ⟨z, hz⟩ := hVexact p q (x p (q + 1) ⟨hpq⟩) hdV0
    let w0 : B.totObj m := B.totSingle (by omega : p + q = m) ((-1 : ℤ) ^ p • z)
    let x1 : B.totObj (m + 1) := x - B.totD m w0
    have hdx1 : ∀ p' q' h', p' < m + 1 → B.totD (m + 1) x1 p' q' h' = 0 := by
      intro p' q' h' hp'
      have hdd : B.totD (m + 1) (B.totD m w0) = 0 := by
        simpa using LinearMap.congr_fun (B.totD_comp_totD m) w0
      have hsub : B.totD (m + 1) x1 = B.totD (m + 1) x - B.totD (m + 1) (B.totD m w0) :=
        map_sub _ _ _
      rw [hsub, hdd, sub_zero]
      exact hdx p' q' h' hp'
    have hx1 : ∀ p' q' h', p' < m + 1 - d' → x1 p' q' h' = 0 := by
      intro p' q' h' hp'
      have hd' := h'.down
      by_cases hlt : p' < p
      · change x p' q' h' - B.totD m w0 p' q' h' = 0
        rw [hx p' q' h' hlt, totD_totSingle_lt _ _ _ _ hlt, sub_self]
      · have hp'eq : p' = p := by omega
        have hq'eq : q' = q + 1 := by omega
        subst hp'eq; subst hq'eq
        change x p (q + 1) h' - B.totD m w0 p (q + 1) h' = 0
        rw [totD_totSingle_self, map_zsmul, smul_smul, ← pow_add, ← two_mul, pow_mul,
            neg_one_sq, one_pow, one_smul, hz, sub_self]
    obtain ⟨w1, hw1⟩ := ih (by omega) x1 hdx1 hx1
    refine ⟨w0 + w1, fun p' q' h' hp' => ?_⟩
    have hsub : x - B.totD m (w0 + w1) = x1 - B.totD m w1 := by
      simp only [x1, map_add]; abel
    rw [hsub]
    exact hw1 p' q' h' hp'

/-- **Acyclic-Columns Theorem:** If every column `0 → A_p → B_{p,0} → B_{p,1} → ⋯` is exact,
then `augToTot : A → Tot(B)` is a quasi-isomorphism! -/
theorem augToTot_isQuasiIso
    (hεInj : ∀ p, Function.Injective (ε p))
    (hV0 : ∀ p (y : B.obj p 0), B.dV p 0 y = 0 → ∃ a : A p, ε p a = y)
    (hVexact : ∀ p q (y : B.obj p (q + 1)), B.dV p (q + 1) y = 0 →
      ∃ z : B.obj p q, B.dV p q z = y) :
    (augToTot B A dA hdA ε hεH hεV).IsQuasiIso := by
  intro n
  cases n with
  | negSucc k =>
    refine ⟨fun x y _ => ?_, fun y => ?_⟩
    · induction x using Submodule.Quotient.induction_on with | H x =>
      induction y using Submodule.Quotient.induction_on with | H y =>
      have : x = y := Subtype.ext rfl
      rw [this]
    · induction y using Submodule.Quotient.induction_on with | H y =>
      refine ⟨Submodule.Quotient.mk ⟨PUnit.unit, rfl⟩, ?_⟩
      congr 1
  | ofNat m =>
    constructor
    · -- Injectivity on H^m
      intro c₁ c₂ hEq
      induction c₁ using Submodule.Quotient.induction_on with | H c₁ =>
      induction c₂ using Submodule.Quotient.induction_on with | H c₂ =>
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at hEq
      rw [Submodule.Quotient.eq] at hEq ⊢
      change c₁.1 - c₂.1 ∈ (KComplex.ofNat A dA hdA).boundaries (Int.ofNat m)
      have hEq : (B.augToTot A dA hdA ε hεH hεV).f (Int.ofNat m) (c₁.1 - c₂.1) ∈
          B.tot.boundaries (Int.ofNat m) := by
        rw [map_sub]
        exact hEq
      set a : A m := c₁.1 - c₂.1
      cases m with
      | zero =>
        obtain ⟨y, hy⟩ := hEq
        have hzero : B.tot.dEq (sub_add_cancel (0 : ℤ) 1) y = 0 := by
          have hy0 : y = PUnit.unit := rfl
          subst hy0; rfl
        rw [hzero] at hy
        have h0 : ε 0 a = 0 := by
          exact congrFun (congrFun (congrFun hy.symm 0) 0) ⟨rfl⟩
        have ha0 : a = 0 := hεInj 0 (h0.trans (map_zero _).symm)
        rw [ha0]; exact Submodule.zero_mem _
      | succ m' =>
        obtain ⟨y, hy⟩ := (KComplex.mem_boundaries_succ_iff B.tot m' _).mp hEq
        let y₀ : B.totObj m' := y
        have hy₀ : B.totD m' y₀ = augFun B A ε (m' + 1) a := hy
        apply (KComplex.mem_boundaries_succ_iff (KComplex.ofNat A dA hdA) m' a).mpr
        have hdy_lt : ∀ p q h, p < m' + 1 → B.totD m' y₀ p q h = 0 := by
          intro p q h hp
          have hd := h.down
          obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
          rw [hy₀]; rfl
        have hy' : ∃ y' : B.totObj m',
            B.totD m' y' = augFun B A ε (m' + 1) a ∧
            ∀ p q h, p < m' → y' p q h = 0 := by
          cases m' with
          | zero => exact ⟨y₀, hy₀, fun p _ _ hp => absurd hp (Nat.not_lt_zero _)⟩
          | succ k =>
            obtain ⟨w, hw⟩ := staircase_push_succ B hVexact k (k + 1) (le_refl _) y₀
              (fun p q h hp => hdy_lt p q h (by omega))
              (fun p _ _ hp => absurd hp (by omega))
            refine ⟨y₀ - B.totD k w, ?_, hw⟩
            rw [map_sub]
            have hdd : B.totD (k + 1) (B.totD k w) = 0 := by
              simpa using LinearMap.congr_fun (B.totD_comp_totD k) w
            rw [hdd, sub_zero, hy₀]
        obtain ⟨y', hy'eq, hy'lt⟩ := hy'
        have hdV0 : B.dV m' 0 (y' m' 0 ⟨Nat.add_zero m'⟩) = 0 := by
          have hm0 : B.totD m' y' m' 1 ⟨by omega⟩ = 0 := by rw [hy'eq]; rfl
          cases m' with
          | zero => rw [totD_zero_succ] at hm0; exact hm0
          | succ k =>
            rw [totD_succ_succ, hy'lt k 1 ⟨by omega⟩ (by omega), map_zero, zero_add] at hm0
            have hneg := congrArg (fun u => (-1 : ℤ) ^ (k + 1) • u) hm0
            simpa [smul_smul, ← pow_add, ← two_mul, pow_mul] using hneg
        obtain ⟨b, hb⟩ := hV0 m' (y' m' 0 ⟨Nat.add_zero m'⟩) hdV0
        refine ⟨b, ?_⟩
        change dA m' b = a
        apply hεInj (m' + 1)
        have hlast := congrFun (congrFun (congrFun hy'eq (m' + 1)) 0) ⟨Nat.add_zero _⟩
        rw [totD_succ_zero, augFun_self] at hlast
        have hcomm := LinearMap.congr_fun (hεH m') b
        simp only [LinearMap.comp_apply] at hcomm
        rw [← hcomm, hb, hlast]
    · -- Surjectivity on H^m
      intro c
      induction c using Submodule.Quotient.induction_on with | H c =>
      rcases c with ⟨x, hx⟩
      have hx' : B.totD m x = 0 := hx
      let x₀ : B.totObj m := x
      have hpush : ∃ x' : B.totObj m,
          B.totD m x' = 0 ∧
          (∀ p q h, p < m → x' p q h = 0) ∧
          (x' - x₀ : B.tot.obj (Int.ofNat m)) ∈ B.tot.boundaries (Int.ofNat m) := by
        cases m with
        | zero =>
          exact ⟨x₀, hx', fun p _ _ hp => absurd hp (Nat.not_lt_zero _),
                 by rw [sub_self]; exact Submodule.zero_mem _⟩
        | succ m' =>
          obtain ⟨w, hw⟩ := staircase_push_succ B hVexact m' (m' + 1) (le_refl _) x₀
            (fun p q h _ => by rw [hx']; rfl)
            (fun p _ _ hp => absurd hp (by omega))
          refine ⟨x₀ - B.totD m' w, ?_, hw, ?_⟩
          · rw [map_sub, hx']
            have hdd : B.totD (m' + 1) (B.totD m' w) = 0 := by
              simpa using LinearMap.congr_fun (B.totD_comp_totD m') w
            rw [hdd, sub_self]
          · exact (KComplex.mem_boundaries_succ_iff B.tot m' (x₀ - B.totD m' w - x₀)).mpr
              ⟨-w, by
                change B.totD m' (-w) = x₀ - B.totD m' w - x₀
                rw [map_neg]
                abel⟩
      obtain ⟨x', hx'd, hx'lt, hx'b⟩ := hpush
      have hdV0 : B.dV m 0 (x' m 0 ⟨Nat.add_zero m⟩) = 0 := by
        have hm0 : B.totD m x' m 1 ⟨by omega⟩ = 0 := by rw [hx'd]; rfl
        cases m with
        | zero => rw [totD_zero_succ] at hm0; exact hm0
        | succ k =>
          rw [totD_succ_succ, hx'lt k 1 ⟨by omega⟩ (by omega), map_zero, zero_add] at hm0
          have hneg := congrArg (fun u => (-1 : ℤ) ^ (k + 1) • u) hm0
          simpa [smul_smul, ← pow_add, ← two_mul, pow_mul] using hneg
      obtain ⟨a, ha⟩ := hV0 m (x' m 0 ⟨Nat.add_zero m⟩) hdV0
      have hda : dA m a = 0 := by
        apply hεInj (m + 1)
        have hcomm := LinearMap.congr_fun (hεH m) a
        simp only [LinearMap.comp_apply] at hcomm
        rw [← hcomm, ha]
        have hlast : B.totD m x' (m + 1) 0 ⟨Nat.add_zero _⟩ = 0 := by rw [hx'd]; rfl
        rw [totD_succ_zero] at hlast
        rw [hlast, map_zero]
      refine ⟨(KComplex.ofNat A dA hdA).mkH m a hda, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq]
      change (augFun B A ε m a - x₀ : B.totObj m) ∈ B.tot.boundaries m
      have haug_eq : augFun B A ε m a = x' := by
        funext p q h
        have hd := h.down
        cases q with
        | zero =>
          have hp : m = p := by omega
          subst hp
          rw [augFun_self, ha]
        | succ q' =>
          rw [augFun_succ, hx'lt p (q' + 1) h (by omega)]
      rw [haug_eq]
      exact hx'b

end AcyclicColumnsProof

section AcyclicRowsProof

variable (B : KBicomplex.{u, v} K)
variable (A : ℕ → Type v) [∀ q, AddCommGroup (A q)] [∀ q, Module K (A q)]
variable (dA : ∀ q, A q →ₗ[K] A (q + 1)) (hdA : ∀ q, (dA (q + 1)).comp (dA q) = 0)
variable (ε : ∀ q, A q →ₗ[K] B.obj 0 q)
variable (hεV : ∀ q, (B.dV 0 q).comp (ε q) = (ε (q + 1)).comp (dA q))
variable (hεH : ∀ q, (B.dH 0 q).comp (ε q) = 0)

/-- **Acyclic-Rows Theorem:** If every row `0 → A_q → B_{0,q} → B_{1,q} → ⋯` is exact,
then `augRowToTot : A → Tot(B)` is a quasi-isomorphism! -/
theorem augRowToTot_isQuasiIso
    (hεInj : ∀ q, Function.Injective (ε q))
    (hH0 : ∀ q (y : B.obj 0 q), B.dH 0 q y = 0 → ∃ a : A q, ε q a = y)
    (hHexact : ∀ p q (y : B.obj (p + 1) q), B.dH (p + 1) q y = 0 →
      ∃ z : B.obj p q, B.dH p q z = y) :
    (augRowToTot B A dA hdA ε hεV hεH).IsQuasiIso :=
  (B.transpose.totTransposeMap_isQuasiIso).comp
    (augToTot_isQuasiIso B.transpose A dA hdA ε hεV hεH hεInj hH0 (fun q p y hy => hHexact p q y hy))

end AcyclicRowsProof

end KBicomplex

namespace KComplex

variable {K : Type u} [CommRing K]

/-- Exactness of `H^{n-1}(B) → H^n(Fib φ) → H^n(A)` at `H^n(Fib φ)`. -/
theorem fib_exact_at_fib {A B : KComplex.{u, v} K} (φ : KChainMap A B) (n : ℤ)
    (z : (fib φ).H n) :
    (fibProj φ).mapH n z = 0 ↔ ∃ b : B.H (n - 1), fibConnecting φ n b = z := by
  induction z using Submodule.Quotient.induction_on with | H z =>
  rcases z with ⟨⟨a, b⟩, hz⟩
  have ha : A.d n a = 0 := congrArg Prod.fst hz
  have hb : φ.f n a - B.dEq (sub_add_cancel n 1) b = 0 :=
    (B.objEq (add_sub_cancel_right n 1).symm).injective
      (by rw [map_zero]; exact congrArg Prod.snd hz)
  constructor
  · intro h0
    change A.mkH n a ha = 0 at h0
    rw [A.mkH_eq_zero_iff] at h0
    obtain ⟨a', ha'⟩ := h0
    let b' : B.obj (n - 1) := b - φ.f (n - 1) a'
    have hb' : B.d (n - 1) b' = 0 := by
      apply (B.objEq (sub_add_cancel n 1)).injective
      rw [map_zero, B.objEq_d, map_sub, φ.comm_dEq (sub_add_cancel n 1), ha']
      have hba : B.dEq (sub_add_cancel n 1) b = φ.f n a := (sub_eq_zero.mp hb).symm
      rw [hba, sub_self]
    refine ⟨B.mkH (n - 1) b' hb', ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    change (0, b') - (a, b) ∈ (fib φ).boundaries n
    refine ⟨(-a', 0), ?_⟩
    have h_eq : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (a'' : A.obj m) (ha'' : A.dEq hm a' = a''),
        (fib φ).dEq hm (-a', 0) = (-a'', B.objEq (by omega) (-φ.f (n - 1) a')) := by
      intro m hm a'' ha''
      subst hm
      refine Prod.ext ?_ ?_
      · change A.d (n - 1) (-a') = -a''
        rw [map_neg, ← ha'']; rfl
      · change B.objEq (add_sub_cancel_right (n - 1) 1).symm
            (φ.f (n - 1) (-a') - B.dEq (sub_add_cancel (n - 1) 1) 0) = _
        simp [map_neg]
    have hpair := h_eq n (sub_add_cancel n 1) a ha'
    simp only [objEq_refl, LinearEquiv.refl_apply] at hpair
    rw [hpair]
    refine Prod.ext (by change -a = 0 - a; abel) (by change -φ.f (n - 1) a' = b' - b; simp [b'])
  · rintro ⟨c, hc⟩
    rw [← hc]
    induction c using Submodule.Quotient.induction_on with | H c =>
    change Submodule.Quotient.mk (⟨0, _⟩ : A.cycles n) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.zero_mem _

/-- Exactness of `H^n(Fib φ) → H^n(A) → H^n(B)` at `H^n(A)`. -/
theorem fib_exact_at_A {A B : KComplex.{u, v} K} (φ : KChainMap A B) (n : ℤ)
    (a : A.H n) :
    φ.mapH n a = 0 ↔ ∃ z : (fib φ).H n, (fibProj φ).mapH n z = a := by
  induction a using Submodule.Quotient.induction_on with | H a =>
  rcases a with ⟨a, ha⟩
  constructor
  · intro h0
    change Submodule.Quotient.mk (⟨φ.f n a, _⟩ : B.cycles n) = 0 at h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨b, hb⟩ : φ.f n a ∈ B.boundaries n := h0
    have hz : (fib φ).d n (a, b) = 0 := by
      refine Prod.ext ha ?_
      change B.objEq (add_sub_cancel_right n 1).symm (φ.f n a - B.dEq (sub_add_cancel n 1) b) = 0
      rw [hb, sub_self, map_zero]
    exact ⟨(fib φ).mkH n (a, b) hz, rfl⟩
  · rintro ⟨z, hz⟩
    induction z using Submodule.Quotient.induction_on with | H z =>
    rcases z with ⟨⟨a', b'⟩, hz'⟩
    rw [← hz]
    change Submodule.Quotient.mk (⟨φ.f n a', _⟩ : B.cycles n) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change φ.f n a' ∈ B.boundaries n
    have hb' : φ.f n a' - B.dEq (sub_add_cancel n 1) b' = 0 :=
      (B.objEq (add_sub_cancel_right n 1).symm).injective
        (by rw [map_zero]; exact congrArg Prod.snd hz')
    exact ⟨b', (sub_eq_zero.mp hb').symm⟩

/-- Exactness of `H^{n-1}(A) → H^{n-1}(B) → H^n(Fib φ)` at `H^{n-1}(B)`. -/
theorem fib_exact_at_B {A B : KComplex.{u, v} K} (φ : KChainMap A B) (n : ℤ)
    (b : B.H (n - 1)) :
    fibConnecting φ n b = 0 ↔ ∃ a : A.H (n - 1), φ.mapH (n - 1) a = b := by
  induction b using Submodule.Quotient.induction_on with | H b =>
  rcases b with ⟨b, hb⟩
  constructor
  · intro h0
    change Submodule.Quotient.mk (⟨(0, b), _⟩ : (fib φ).cycles n) = 0 at h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨⟨a', b'⟩, hab⟩ : ((0, b) : (fib φ).obj n) ∈ (fib φ).boundaries n := h0
    have h1 : (n - 1) + 1 = n := sub_add_cancel n 1
    have hda' : A.d (n - 1) a' = 0 := by
      have hf : ((fib φ).dEq h1 (a', b')).1 = 0 := congrArg Prod.fst hab
      have h_eq : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (p : (fib φ).obj (n - 1)),
          ((fib φ).dEq hm p).1 = A.dEq hm p.1 := by
        intro m hm p; subst hm; rfl
      rw [h_eq n h1 (a', b')] at hf
      exact (A.objEq h1).injective (by rw [A.objEq_d, hf, map_zero])
    refine ⟨A.mkH (n - 1) a' hda', ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    change φ.f (n - 1) a' - b ∈ B.boundaries (n - 1)
    have hsnd : ((fib φ).dEq h1 (a', b')).2 = b := congrArg Prod.snd hab
    have h_snd : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (p : (fib φ).obj (n - 1)),
        ((fib φ).dEq hm p).2 =
          B.objEq (by omega) (φ.f (n - 1) p.1 - B.dEq (sub_add_cancel (n - 1) 1) p.2) := by
      intro m hm p; subst hm; rfl
    rw [h_snd n h1 (a', b')] at hsnd
    have hdiff : φ.f (n - 1) a' - B.dEq (sub_add_cancel (n - 1) 1) b' = b := by
      simpa using hsnd
    refine ⟨b', ?_⟩
    exact eq_sub_of_add_eq (by rw [← hdiff]; abel)
  · rintro ⟨a, ha⟩
    induction a using Submodule.Quotient.induction_on with | H a =>
    rcases a with ⟨a, ha'⟩
    rw [← ha]
    change Submodule.Quotient.mk (⟨(0, φ.f (n - 1) a), _⟩ : (fib φ).cycles n) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change ((0, φ.f (n - 1) a) : (fib φ).obj n) ∈ (fib φ).boundaries n
    refine ⟨(a, 0), ?_⟩
    have h_pair : ∀ (m : ℤ) (hm : (n - 1) + 1 = m),
        (fib φ).dEq hm (a, 0) = (A.dEq hm a, B.objEq (by omega) (φ.f (n - 1) a)) := by
      intro m hm; subst hm
      refine Prod.ext rfl ?_
      change B.objEq (add_sub_cancel_right (n - 1) 1).symm
          (φ.f (n - 1) a - B.dEq (sub_add_cancel (n - 1) 1) 0) = _
      simp
    rw [h_pair n (sub_add_cancel n 1)]
    refine Prod.ext ?_ (by simp)
    rw [← A.objEq_d, ha', map_zero]

/-- **5-Lemma for Mapping Fibers:** If `fA` and `fB` are quasi-isomorphisms in a commuting square,
then `fibMap fA fB hsq : Fib(φ₁) → Fib(φ₂)` is a quasi-isomorphism! -/
theorem fibMap_isQuasiIso {A₁ B₁ A₂ B₂ : KComplex.{u, v} K}
    {φ₁ : KChainMap A₁ B₁} {φ₂ : KChainMap A₂ B₂}
    (fA : KChainMap A₁ A₂) (fB : KChainMap B₁ B₂) (hsq : φ₂.comp fA = fB.comp φ₁)
    (hfA : fA.IsQuasiIso) (hfB : fB.IsQuasiIso) :
    (fibMap fA fB hsq).IsQuasiIso := by
  intro n
  have hsqH : ∀ k, (φ₂.mapH k).comp (fA.mapH k) = (fB.mapH k).comp (φ₁.mapH k) := fun k => by
    rw [← KChainMap.mapH_comp, hsq, KChainMap.mapH_comp]
  have hprojH : ((fibProj φ₂).mapH n).comp ((fibMap fA fB hsq).mapH n) =
      (fA.mapH n).comp ((fibProj φ₁).mapH n) := by
    rw [← KChainMap.mapH_comp, fibMap_proj, KChainMap.mapH_comp]
  constructor
  · intro x y hxy
    rw [← sub_eq_zero] at hxy ⊢
    rw [← map_sub] at hxy
    set z := x - y
    have hp2 : (fA.mapH n) ((fibProj φ₁).mapH n z) = 0 := by
      have := LinearMap.congr_fun hprojH z
      simp only [LinearMap.comp_apply] at this
      rw [← this, hxy, map_zero]
    have hp1 : (fibProj φ₁).mapH n z = 0 := (hfA n).1 (by simpa using hp2)
    obtain ⟨b, hb⟩ := (fib_exact_at_fib φ₁ n z).mp hp1
    have hc2 : fibConnecting φ₂ n (fB.mapH (n - 1) b) = 0 := by
      have := LinearMap.congr_fun (fibMap_connecting fA fB hsq n) b
      simp only [LinearMap.comp_apply] at this
      rw [← this, hb, hxy]
    obtain ⟨a₂, ha₂⟩ := (fib_exact_at_B φ₂ n (fB.mapH (n - 1) b)).mp hc2
    obtain ⟨a₁, ha₁⟩ := (hfA (n - 1)).2 a₂
    have hφb : fB.mapH (n - 1) (φ₁.mapH (n - 1) a₁) = fB.mapH (n - 1) b := by
      have := LinearMap.congr_fun (hsqH (n - 1)) a₁
      simp only [LinearMap.comp_apply] at this
      rw [← this, ha₁, ha₂]
    have hbEq : φ₁.mapH (n - 1) a₁ = b := (hfB (n - 1)).1 hφb
    rw [← hb]
    exact (fib_exact_at_B φ₁ n b).mpr ⟨a₁, hbEq⟩
  · intro z₂
    obtain ⟨a₁, ha₁⟩ := (hfA n).2 ((fibProj φ₂).mapH n z₂)
    have hφa₁ : fB.mapH n (φ₁.mapH n a₁) = 0 := by
      have := LinearMap.congr_fun (hsqH n) a₁
      simp only [LinearMap.comp_apply] at this
      rw [← this, ha₁]
      exact (fib_exact_at_A φ₂ n _).mpr ⟨z₂, rfl⟩
    have hφa₁0 : φ₁.mapH n a₁ = 0 := (hfB n).1 (by simpa using hφa₁)
    obtain ⟨z₁, hz₁⟩ := (fib_exact_at_A φ₁ n a₁).mp hφa₁0
    have hdiff_proj : (fibProj φ₂).mapH n (z₂ - (fibMap fA fB hsq).mapH n z₁) = 0 := by
      rw [map_sub]
      have := LinearMap.congr_fun hprojH z₁
      simp only [LinearMap.comp_apply] at this
      rw [this, hz₁, ha₁, sub_self]
    obtain ⟨b₂, hb₂⟩ := (fib_exact_at_fib φ₂ n _).mp hdiff_proj
    obtain ⟨b₁, hb₁⟩ := (hfB (n - 1)).2 b₂
    refine ⟨z₁ + fibConnecting φ₁ n b₁, ?_⟩
    rw [map_add]
    have := LinearMap.congr_fun (fibMap_connecting fA fB hsq n) b₁
    simp only [LinearMap.comp_apply] at this
    rw [this, hb₁, hb₂, add_sub_cancel]

/-- If `H^{n+1}(Fib f) = 0`, then `fibCompMap f g : H^n(Fib (g ∘ f)) → H^n(Fib g)` is surjective! -/
lemma fibCompMap_surjective_of_fib_vanish {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (h1 : Subsingleton ((fib f).H (n + 1))) :
    Function.Surjective ((fibCompMap f g).mapH n) := by
  have hf_surj : Function.Surjective (f.mapH n) := fun b => by
    have h_aux : ∀ (m : ℤ) (hm' : m - 1 = n),
        Subsingleton ((fib f).H m) → ∃ a : A.H n, f.mapH n a = b := by
      intro m hm' hsub
      subst hm'
      have hb0 : fibConnecting f m b = 0 := Subsingleton.elim _ _
      exact (fib_exact_at_B f m b).mp hb0
    exact h_aux (n + 1) (add_sub_cancel_right n 1) h1
  intro z
  obtain ⟨a, ha⟩ := hf_surj ((fibProj g).mapH n z)
  have hgf : (g.comp f).mapH n a = 0 := by
    rw [KChainMap.mapH_comp, LinearMap.comp_apply, ha]
    exact (fib_exact_at_A g n _).mpr ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := (fib_exact_at_A (g.comp f) n a).mp hgf
  have hdiff : (fibProj g).mapH n (z - (fibCompMap f g).mapH n w) = 0 := by
    rw [map_sub]
    have hproj : ((fibProj g).mapH n).comp ((fibCompMap f g).mapH n) =
        (f.mapH n).comp ((fibProj (g.comp f)).mapH n) := by
      rw [← KChainMap.mapH_comp, fibCompMap, fibMap_proj, KChainMap.mapH_comp]
    have := LinearMap.congr_fun hproj w
    simp only [LinearMap.comp_apply] at this
    rw [this, hw, ha, sub_self]
  obtain ⟨c, hc⟩ := (fib_exact_at_fib g n _).mp hdiff
  refine ⟨w + fibConnecting (g.comp f) n c, ?_⟩
  rw [map_add]
  have hconn := LinearMap.congr_fun
    (fibMap_connecting (φ₁ := g.comp f) (φ₂ := g) f (KChainMap.id C)
      (by apply KChainMap.ext; intro k; rfl) n) c
  simp only [LinearMap.comp_apply, KChainMap.mapH_id, LinearMap.id_apply] at hconn
  change (fibCompMap f g).mapH n (fibConnecting (g.comp f) n c) = fibConnecting g n c at hconn
  rw [hconn, hc, add_sub_cancel]

/-- If `H^n(Fib f) = 0` and `H^n(Fib g) = 0`, then `H^n(Fib (g ∘ f)) = 0`!
(Used for closed-subset stratification `B' ⊂ B ⊂ Y`.) -/
lemma fib_comp_vanish_of_vanish {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (hf : Subsingleton ((fib f).H n)) (hg : Subsingleton ((fib g).H n)) :
    Subsingleton ((fib (g.comp f)).H n) := by
  refine ⟨fun x y => ?_⟩
  rw [← sub_eq_zero]
  set z := x - y
  have hz_g : (fibCompMap f g).mapH n z = 0 := Subsingleton.elim _ _
  have hf_proj : f.mapH n ((fibProj (g.comp f)).mapH n z) = 0 := by
    have hproj : ((fibProj g).mapH n).comp ((fibCompMap f g).mapH n) =
        (f.mapH n).comp ((fibProj (g.comp f)).mapH n) := by
      rw [← KChainMap.mapH_comp, fibCompMap, fibMap_proj, KChainMap.mapH_comp]
    have := LinearMap.congr_fun hproj z
    simp only [LinearMap.comp_apply] at this
    rw [← this, hz_g, map_zero]
  obtain ⟨w, hw⟩ := (fib_exact_at_A f n _).mp hf_proj
  have hw0 : w = 0 := Subsingleton.elim _ _
  have hproj0 : (fibProj (g.comp f)).mapH n z = 0 := by rw [← hw, hw0, map_zero]
  obtain ⟨c, hc⟩ := (fib_exact_at_fib (g.comp f) n z).mp hproj0
  have hdc : fibConnecting g n c = 0 := Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := (fib_exact_at_B g n c).mp hdc
  have hdb : fibConnecting f n b = 0 := Subsingleton.elim _ _
  obtain ⟨a, ha⟩ := (fib_exact_at_B f n b).mp hdb
  rw [← hc]
  exact (fib_exact_at_B (g.comp f) n c).mpr ⟨a, by
    rw [KChainMap.mapH_comp, LinearMap.comp_apply, ha, hb]⟩

end KComplex

end HodgeComputer.CechDeRham

end

universe u v

theorem solution : HodgeComputer.CechDeRham.BicomplexTheorems.{u, v} where
  totTransposeMap_isQuasiIso := @HodgeComputer.CechDeRham.KBicomplex.totTransposeMap_isQuasiIso.{u, v}
  augToTot_isQuasiIso := @HodgeComputer.CechDeRham.KBicomplex.augToTot_isQuasiIso.{u, v}
  augRowToTot_isQuasiIso := @HodgeComputer.CechDeRham.KBicomplex.augRowToTot_isQuasiIso.{u, v}
  fib_exact_at_fib := @HodgeComputer.CechDeRham.KComplex.fib_exact_at_fib.{u, v}
  fib_exact_at_A := @HodgeComputer.CechDeRham.KComplex.fib_exact_at_A.{u, v}
  fib_exact_at_B := @HodgeComputer.CechDeRham.KComplex.fib_exact_at_B.{u, v}
  fibMap_isQuasiIso := @HodgeComputer.CechDeRham.KComplex.fibMap_isQuasiIso.{u, v}
  fibCompMap_surjective_of_fib_vanish := @HodgeComputer.CechDeRham.KComplex.fibCompMap_surjective_of_fib_vanish.{u, v}
  fib_comp_vanish_of_vanish := @HodgeComputer.CechDeRham.KComplex.fib_comp_vanish_of_vanish.{u, v}
