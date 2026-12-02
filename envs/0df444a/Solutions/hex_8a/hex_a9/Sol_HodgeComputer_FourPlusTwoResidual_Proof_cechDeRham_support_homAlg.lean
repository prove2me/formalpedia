-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_homAlg
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:11:56.181094+00:00
-- url     : https://prove2.me/submissions/489b7fc1-8869-47ba-9531-e548e80ff563

import Definitions.hex_6b.hex_e0.Def_HodgeComputerFormal_CechDeRham_Support1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u v

namespace KComplex

section HomAlgProof

variable {K : Type u} [CommRing K]

theorem kerToFib_isQuasiIso {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (hsurj : ∀ n, Function.Surjective (φ.f n)) :
    (kerToFib φ).IsQuasiIso := by
  intro n
  have h1 : (n - 1) + 1 = n := sub_add_cancel n 1
  have h2 : (n - 2) + 1 = n - 1 := by omega
  have hker_dEq : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (a : (ker φ).obj (n - 1)),
      ((ker φ).dEq hm a).1 = A.dEq hm a.1 := by
    intro m hm a; subst hm; rfl
  have hfib_dEq : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (p : (fib φ).obj (n - 1)),
      (fib φ).dEq hm p =
        (A.dEq hm p.1,
         B.objEq (by omega) (φ.f (n - 1) p.1 - B.dEq (sub_add_cancel (n - 1) 1) p.2)) := by
    intro m hm p; subst hm; rfl
  constructor
  · -- Injectivity on `H^n`
    intro x₁ x₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    set x0 := x₁ - x₂
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective ((ker φ).boundariesInCycles n) x0
    rw [← hx] at hEq ⊢
    change Submodule.Quotient.mk (p := (fib φ).boundariesInCycles n)
      (⟨(x.1.1, 0), by
        change (fib φ).d n ((kerToFib φ).f n x.1) = 0
        rw [(kerToFib φ).comm_apply n x.1, x.2, map_zero]⟩ : (fib φ).cycles n) = 0 at hEq
    rw [Submodule.Quotient.mk_eq_zero] at hEq
    obtain ⟨⟨a', b'⟩, hab⟩ : ((x.1.1, 0) : (fib φ).obj n) ∈ (fib φ).boundaries n := hEq
    rw [hfib_dEq n h1 (a', b')] at hab
    have ha : A.dEq h1 a' = x.1.1 := congrArg Prod.fst hab
    have hb : φ.f (n - 1) a' - B.dEq (sub_add_cancel (n - 1) 1) b' = 0 := by
      have h0 := congrArg Prod.snd hab
      simpa using h0
    obtain ⟨c, hc⟩ := hsurj (n - 1 - 1) b'
    have hker_mem : a' - A.dEq (sub_add_cancel (n - 1) 1) c ∈ LinearMap.ker (φ.f (n - 1)) := by
      rw [LinearMap.mem_ker, map_sub, ← φ.comm_dEq (sub_add_cancel (n - 1) 1) c, hc]
      exact hb
    rw [Submodule.Quotient.mk_eq_zero]
    let z : (ker φ).obj (n - 1) := ⟨a' - A.dEq (sub_add_cancel (n - 1) 1) c, hker_mem⟩
    refine ⟨z, Subtype.ext ?_⟩
    rw [hker_dEq n h1 z]
    change A.dEq h1 (a' - A.dEq (sub_add_cancel (n - 1) 1) c) = x.1.1
    rw [map_sub, ha]
    have hdd : A.dEq h1 (A.dEq (sub_add_cancel (n - 1) 1) c) = 0 := by
      have hstep : ∀ (k₁ k₂ : ℤ) (hk₁ : (n - 1 - 1) + 1 = k₁) (hk₂ : k₁ + 1 = k₂),
          A.dEq hk₂ (A.dEq hk₁ c) = 0 := by
        intro k₁ k₂ hk₁ hk₂; subst hk₁; subst hk₂; exact A.d_comp_d_apply (n - 1 - 1) c
      exact hstep (n - 1) n (sub_add_cancel (n - 1) 1) h1
    rw [hdd, sub_zero]
  · -- Surjectivity on `H^n`
    intro z
    induction z using Submodule.Quotient.induction_on with | H z =>
    rcases z with ⟨⟨a, b⟩, hz⟩
    have hda : A.d n a = 0 := congrArg Prod.fst hz
    have hφa : φ.f n a - B.dEq (sub_add_cancel n 1) b = 0 := by
      have h0 := congrArg Prod.snd hz
      exact (B.objEq (add_sub_cancel_right n 1).symm).injective (by rw [map_zero]; exact h0)
    obtain ⟨c, hc⟩ := hsurj (n - 1) b
    have hker_mem : a - A.dEq h1 c ∈ LinearMap.ker (φ.f n) := by
      rw [LinearMap.mem_ker, map_sub, ← φ.comm_dEq h1 c, hc]
      exact hφa
    have hcyc : (ker φ).d n ⟨a - A.dEq h1 c, hker_mem⟩ = 0 := by
      apply Subtype.ext
      change A.d n (a - A.dEq h1 c) = 0
      rw [map_sub, hda]
      have hdd : A.d n (A.dEq h1 c) = 0 := by
        have hstep : ∀ (k : ℤ) (hk : (n - 1) + 1 = k), A.d k (A.dEq hk c) = 0 := by
          intro k hk; subst hk; exact A.d_comp_d_apply (n - 1) c
        exact hstep n h1
      rw [hdd, sub_zero]
    refine ⟨(ker φ).mkH n ⟨a - A.dEq h1 c, hker_mem⟩ hcyc, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    change ((a - A.dEq h1 c, 0) - (a, b) : (fib φ).obj n) ∈ (fib φ).boundaries n
    refine ⟨(-c, 0), ?_⟩
    rw [hfib_dEq n h1 (-c, 0)]
    refine Prod.ext ?_ ?_
    · change A.dEq h1 (-c) = (a - A.dEq h1 c) - a
      rw [map_neg]; abel
    · change B.objEq (by omega) (φ.f (n - 1) (-c) - B.dEq (sub_add_cancel (n - 1) 1) 0) = 0 - b
      simp [map_neg, hc]

theorem fibComp_exact_at_mid {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ) (z : (fib (g.comp f)).H n) :
    (fibCompMap f g).mapH n z = 0 ↔
      ∃ x : (fib f).H n, (fibCompIncl f g).mapH n x = z := by
  induction z using Submodule.Quotient.induction_on with | H z =>
  rcases z with ⟨⟨a, c⟩, hz⟩
  have hda : A.d n a = 0 := congrArg Prod.fst hz
  have hgf : g.f n (f.f n a) - C.dEq (sub_add_cancel n 1) c = 0 := by
    have h0 := congrArg Prod.snd hz
    exact (C.objEq (add_sub_cancel_right n 1).symm).injective (by rw [map_zero]; exact h0)
  have h1 : (n - 1) + 1 = n := sub_add_cancel n 1
  have hfibg_dEq : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (p : (fib g).obj (n - 1)),
      (fib g).dEq hm p =
        (B.dEq hm p.1,
         C.objEq (by omega) (g.f (n - 1) p.1 - C.dEq (sub_add_cancel (n - 1) 1) p.2)) := by
    intro m hm p; subst hm; rfl
  have hfibgf_dEq : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (p : (fib (g.comp f)).obj (n - 1)),
      (fib (g.comp f)).dEq hm p =
        (A.dEq hm p.1,
         C.objEq (by omega) (g.f (n - 1) (f.f (n - 1) p.1) - C.dEq (sub_add_cancel (n - 1) 1) p.2)) := by
    intro m hm p; subst hm; rfl
  constructor
  · intro h0
    change Submodule.Quotient.mk (⟨(f.f n a, c), _⟩ : (fib g).cycles n) = 0 at h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨⟨b', c'⟩, hbc⟩ : ((f.f n a, c) : (fib g).obj n) ∈ (fib g).boundaries n := h0
    rw [hfibg_dEq n h1 (b', c')] at hbc
    have hdb' : B.dEq h1 b' = f.f n a := congrArg Prod.fst hbc
    have hc' : g.f (n - 1) b' - C.dEq (sub_add_cancel (n - 1) 1) c' = c := by
      simpa using congrArg Prod.snd hbc
    have hx_cyc : (fib f).d n (a, b') = 0 := by
      refine Prod.ext hda ?_
      change B.objEq (add_sub_cancel_right n 1).symm (f.f n a - B.dEq h1 b') = 0
      rw [hdb', sub_self, map_zero]
    refine ⟨(fib f).mkH n (a, b') hx_cyc, ?_⟩
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    change ((a, g.f (n - 1) b') - (a, c) : (fib (g.comp f)).obj n) ∈ (fib (g.comp f)).boundaries n
    refine ⟨(0, -c'), ?_⟩
    rw [hfibgf_dEq n h1 (0, -c')]
    refine Prod.ext (by change A.dEq h1 0 = a - a; rw [map_zero, sub_self]) ?_
    change C.objEq (by omega)
        (g.f (n - 1) (f.f (n - 1) 0) - C.dEq (sub_add_cancel (n - 1) 1) (-c')) =
      g.f (n - 1) b' - c
    simp only [map_zero, map_neg, sub_neg_eq_add, zero_add, objEq_refl, LinearEquiv.refl_apply]
    exact eq_sub_of_add_eq (by rw [← hc']; abel)
  · rintro ⟨x, hx⟩
    rw [← hx]
    induction x using Submodule.Quotient.induction_on with | H x =>
    rcases x with ⟨⟨a', b'⟩, hx'⟩
    have hfa' : f.f n a' - B.dEq h1 b' = 0 :=
      (B.objEq (add_sub_cancel_right n 1).symm).injective (by rw [map_zero]; exact congrArg Prod.snd hx')
    change Submodule.Quotient.mk (⟨(f.f n a', g.f (n - 1) b'), _⟩ : (fib g).cycles n) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨(b', 0), ?_⟩
    rw [hfibg_dEq n h1 (b', 0)]
    refine Prod.ext (sub_eq_zero.mp hfa').symm ?_
    simp

/-- Octahedral exactness at `H^n(Fib g)`. -/
theorem fibComp_exact_at_right {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ) (y : (fib g).H n) :
    fibCompConnecting f g n y = 0 ↔
      ∃ z : (fib (g.comp f)).H n, (fibCompMap f g).mapH n z = y := by
  constructor
  · intro h0
    have h0' : fibConnecting f (n + 1)
        (B.H_equiv (add_sub_cancel_right n 1).symm ((fibProj g).mapH n y)) = 0 := h0
    obtain ⟨a_cls, ha_cls⟩ := (fib_exact_at_B f (n + 1) _).mp h0'
    have hfa : f.mapH n ((A.H_equiv (add_sub_cancel_right n 1)) a_cls) = (fibProj g).mapH n y := by
      have hcomm : ∀ (i j : ℤ) (hij : i = j) (u : A.H i),
          f.mapH j (A.H_equiv hij u) = B.H_equiv hij (f.mapH i u) := by
        intro i j hij u; subst hij; rfl
      rw [hcomm (n + 1 - 1) n (add_sub_cancel_right n 1) a_cls, ha_cls]
      have hH_inv : ∀ (i j : ℤ) (hij : i = j) (u : B.H i),
          B.H_equiv hij.symm (B.H_equiv hij u) = u := by
        intro i j hij u; subst hij; rfl
      exact hH_inv n (n + 1 - 1) (add_sub_cancel_right n 1).symm _
    set a0 := A.H_equiv (add_sub_cancel_right n 1) a_cls
    have hgf0 : (g.comp f).mapH n a0 = 0 := by
      rw [KChainMap.mapH_comp, LinearMap.comp_apply, hfa]
      exact (fib_exact_at_A g n _).mpr ⟨y, rfl⟩
    obtain ⟨z₀, hz₀⟩ := (fib_exact_at_A (g.comp f) n a0).mp hgf0
    have hdiff : (fibProj g).mapH n (y - (fibCompMap f g).mapH n z₀) = 0 := by
      rw [map_sub]
      have hproj : ((fibProj g).mapH n).comp ((fibCompMap f g).mapH n) =
          (f.mapH n).comp ((fibProj (g.comp f)).mapH n) := by
        rw [← KChainMap.mapH_comp, fibCompMap, fibMap_proj, KChainMap.mapH_comp]
      have := LinearMap.congr_fun hproj z₀
      simp only [LinearMap.comp_apply] at this
      rw [this, hz₀, hfa, sub_self]
    obtain ⟨c, hc⟩ := (fib_exact_at_fib g n _).mp hdiff
    refine ⟨z₀ + fibConnecting (g.comp f) n c, ?_⟩
    rw [map_add]
    have hconn := LinearMap.congr_fun
      (fibMap_connecting (φ₁ := g.comp f) (φ₂ := g) f (KChainMap.id C)
        (by apply KChainMap.ext; intro k; rfl) n) c
    simp only [LinearMap.comp_apply, KChainMap.mapH_id, LinearMap.id_apply] at hconn
    change (fibCompMap f g).mapH n (fibConnecting (g.comp f) n c) = fibConnecting g n c at hconn
    rw [hconn, hc, add_sub_cancel]
  · rintro ⟨z, hz⟩
    rw [← hz]
    change fibConnecting f (n + 1)
      (B.H_equiv (add_sub_cancel_right n 1).symm ((fibProj g).mapH n ((fibCompMap f g).mapH n z))) = 0
    have hproj : (fibProj g).mapH n ((fibCompMap f g).mapH n z) =
        f.mapH n ((fibProj (g.comp f)).mapH n z) := by
      have := LinearMap.congr_fun
        (show ((fibProj g).mapH n).comp ((fibCompMap f g).mapH n) =
            (f.mapH n).comp ((fibProj (g.comp f)).mapH n) by
          rw [← KChainMap.mapH_comp, fibCompMap, fibMap_proj, KChainMap.mapH_comp]) z
      exact this
    rw [hproj]
    refine (fib_exact_at_B f (n + 1) _).mpr ⟨A.H_equiv (add_sub_cancel_right n 1).symm
      ((fibProj (g.comp f)).mapH n z), ?_⟩
    have hcomm : ∀ (i j : ℤ) (hij : i = j) (u : A.H i),
        f.mapH j (A.H_equiv hij u) = B.H_equiv hij (f.mapH i u) := by
      intro i j hij u; subst hij; rfl
    exact hcomm n (n + 1 - 1) (add_sub_cancel_right n 1).symm _

/-- Octahedral exactness at `H^{n+1}(Fib f)`. -/
theorem fibComp_exact_at_left {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ) (x : (fib f).H (n + 1)) :
    (fibCompIncl f g).mapH (n + 1) x = 0 ↔
      ∃ y : (fib g).H n, fibCompConnecting f g n y = x := by
  constructor
  · intro h0
    have hproj : (fibProj f).mapH (n + 1) x = 0 := by
      have hp : ((fibProj (g.comp f)).mapH (n + 1)).comp ((fibCompIncl f g).mapH (n + 1)) =
          (fibProj f).mapH (n + 1) := by
        rw [← KChainMap.mapH_comp, fibCompIncl, fibMap_proj, KChainMap.id_comp]
      have := LinearMap.congr_fun hp x
      simp only [LinearMap.comp_apply] at this
      rw [← this, h0, map_zero]
    obtain ⟨b, hb⟩ := (fib_exact_at_fib f (n + 1) x).mp hproj
    have hconn : fibConnecting (g.comp f) (n + 1) (g.mapH (n + 1 - 1) b) = 0 := by
      have hc := LinearMap.congr_fun
        (fibMap_connecting (φ₁ := f) (φ₂ := g.comp f) (KChainMap.id A) g
          (by apply KChainMap.ext; intro k; rfl) (n + 1)) b
      simp only [LinearMap.comp_apply] at hc
      change (fibCompIncl f g).mapH (n + 1) (fibConnecting f (n + 1) b) =
        fibConnecting (g.comp f) (n + 1) (g.mapH (n + 1 - 1) b) at hc
      rw [← hc, hb, h0]
    obtain ⟨a, ha⟩ := (fib_exact_at_B (g.comp f) (n + 1) _).mp hconn
    have hgb : g.mapH (n + 1 - 1) (b - f.mapH (n + 1 - 1) a) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, ← KChainMap.mapH_comp, ha, sub_self]
    have hgb' : g.mapH n (B.H_equiv (add_sub_cancel_right n 1) (b - f.mapH (n + 1 - 1) a)) = 0 := by
      have hcomm : ∀ (i j : ℤ) (hij : i = j) (u : B.H i),
          g.mapH j (B.H_equiv hij u) = C.H_equiv hij (g.mapH i u) := by
        intro i j hij u; subst hij; rfl
      rw [hcomm (n + 1 - 1) n (add_sub_cancel_right n 1), hgb, map_zero]
    obtain ⟨y, hy⟩ := (fib_exact_at_A g n _).mp hgb'
    refine ⟨y, ?_⟩
    change fibConnecting f (n + 1) (B.H_equiv (add_sub_cancel_right n 1).symm ((fibProj g).mapH n y)) = x
    have hH_inv : ∀ (i j : ℤ) (hij : i = j) (u : B.H i),
        B.H_equiv hij.symm (B.H_equiv hij u) = u := by
      intro i j hij u; subst hij; rfl
    rw [hy, hH_inv (n + 1 - 1) n (add_sub_cancel_right n 1), map_sub, hb]
    have hf0 : fibConnecting f (n + 1) (f.mapH (n + 1 - 1) a) = 0 :=
      (fib_exact_at_B f (n + 1) _).mpr ⟨a, rfl⟩
    rw [hf0, sub_zero]
  · rintro ⟨y, hy⟩
    rw [← hy]
    change (fibCompIncl f g).mapH (n + 1)
      (fibConnecting f (n + 1) (B.H_equiv (add_sub_cancel_right n 1).symm ((fibProj g).mapH n y))) = 0
    have hc := LinearMap.congr_fun
      (fibMap_connecting (φ₁ := f) (φ₂ := g.comp f) (KChainMap.id A) g
        (by apply KChainMap.ext; intro k; rfl) (n + 1))
      (B.H_equiv (add_sub_cancel_right n 1).symm ((fibProj g).mapH n y))
    simp only [LinearMap.comp_apply] at hc
    change (fibCompIncl f g).mapH (n + 1) (fibConnecting f (n + 1) _) =
      fibConnecting (g.comp f) (n + 1) (g.mapH (n + 1 - 1) _) at hc
    rw [hc]
    have hcomm : ∀ (i j : ℤ) (hij : i = j) (u : B.H i),
        g.mapH j (B.H_equiv hij u) = C.H_equiv hij (g.mapH i u) := by
      intro i j hij u; subst hij; rfl
    rw [hcomm n (n + 1 - 1) (add_sub_cancel_right n 1).symm,
        (fib_exact_at_A g n _).mpr ⟨y, rfl⟩, map_zero, map_zero]

/-- **Octahedral 5-Lemma for Mapping Fibers:** In a commuting 3×2 diagram of chain complexes,
if `Fib(f₁) → Fib(f₂)` and `Fib(g₁) → Fib(g₂)` are quasi-isos, then
`Fib(g₁ ∘ f₁) → Fib(g₂ ∘ f₂)` is a quasi-iso! -/
theorem fibComp_five_lemma {A₁ B₁ C₁ A₂ B₂ C₂ : KComplex.{u, v} K}
    {f₁ : KChainMap A₁ B₁} {g₁ : KChainMap B₁ C₁}
    {f₂ : KChainMap A₂ B₂} {g₂ : KChainMap B₂ C₂}
    (pA : KChainMap A₁ A₂) (pB : KChainMap B₁ B₂) (pC : KChainMap C₁ C₂)
    (h1 : f₂.comp pA = pB.comp f₁) (h2 : g₂.comp pB = pC.comp g₁)
    (hL : (fibMap pA pB h1).IsQuasiIso) (hR : (fibMap pB pC h2).IsQuasiIso) :
    (fibMap pA pC (by rw [KChainMap.comp_assoc, h1, ← KChainMap.comp_assoc, h2,
      KChainMap.comp_assoc])).IsQuasiIso := by
  set pM := fibMap pA pC (by rw [KChainMap.comp_assoc, h1, ← KChainMap.comp_assoc, h2,
    KChainMap.comp_assoc])
  set pL := fibMap pA pB h1
  set pR := fibMap pB pC h2
  have hsqI : ∀ k, ((fibCompIncl f₂ g₂).mapH k).comp (pL.mapH k) =
      (pM.mapH k).comp ((fibCompIncl f₁ g₁).mapH k) := fun k => by
    rw [← KChainMap.mapH_comp, fibCompIncl_natural pA pB pC h1 h2, KChainMap.mapH_comp]
  have hsqM : ∀ k, ((fibCompMap f₂ g₂).mapH k).comp (pM.mapH k) =
      (pR.mapH k).comp ((fibCompMap f₁ g₁).mapH k) := fun k => by
    rw [← KChainMap.mapH_comp, fibCompMap_natural pA pB pC h1 h2, KChainMap.mapH_comp]
  have hsqC : ∀ k, (pL.mapH (k + 1)).comp (fibCompConnecting f₁ g₁ k) =
      (fibCompConnecting f₂ g₂ k).comp (pR.mapH k) :=
    fibCompConnecting_natural pA pB pC h1 h2
  intro n
  constructor
  · -- Injectivity
    intro x₁ x₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    set z := x₁ - x₂
    have hR0 : pR.mapH n ((fibCompMap f₁ g₁).mapH n z) = 0 := by
      have := LinearMap.congr_fun (hsqM n) z
      simp only [LinearMap.comp_apply] at this
      rw [← this, hEq, map_zero]
    have hM0 : (fibCompMap f₁ g₁).mapH n z = 0 := (hR n).1 (hR0.trans (map_zero _).symm)
    obtain ⟨x, hx⟩ := (fibComp_exact_at_mid f₁ g₁ n z).mp hM0
    have hI2 : (fibCompIncl f₂ g₂).mapH n (pL.mapH n x) = 0 := by
      have := LinearMap.congr_fun (hsqI n) x
      simp only [LinearMap.comp_apply] at this
      rw [this, hx, hEq]
    have hn : (n - 1) + 1 = n := sub_add_cancel n 1
    have hL0 : ∃ y₂ : (fib g₂).H (n - 1),
        (fib f₂).H_equiv hn (fibCompConnecting f₂ g₂ (n - 1) y₂) = pL.mapH n x := by
      have hcomm : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (u : (fib f₂).H m),
          (fibCompIncl f₂ g₂).mapH m u = 0 →
            ∃ y₂ : (fib g₂).H (n - 1), (fib f₂).H_equiv hm (fibCompConnecting f₂ g₂ (n - 1) y₂) = u := by
        intro m hm u hu; subst hm
        obtain ⟨y₂, hy₂⟩ := (fibComp_exact_at_left f₂ g₂ (n - 1) u).mp hu
        exact ⟨y₂, hy₂⟩
      exact hcomm n hn (pL.mapH n x) hI2
    obtain ⟨y₂, hy₂⟩ := hL0
    obtain ⟨y₁, hy₁⟩ := (hR (n - 1)).2 y₂
    have hx_eq : pL.mapH n x = pL.mapH n ((fib f₁).H_equiv hn (fibCompConnecting f₁ g₁ (n - 1) y₁)) := by
      rw [← hy₂, ← hy₁]
      have hcomm : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (u : (fib f₁).H ((n - 1) + 1)),
          pL.mapH m ((fib f₁).H_equiv hm u) = (fib f₂).H_equiv hm (pL.mapH ((n - 1) + 1) u) := by
        intro m hm u; subst hm; rfl
      rw [hcomm n hn]
      congr 1
      exact (LinearMap.congr_fun (hsqC (n - 1)) y₁).symm
    have hx' : x = (fib f₁).H_equiv hn (fibCompConnecting f₁ g₁ (n - 1) y₁) := (hL n).1 hx_eq
    rw [← hx, hx']
    have hzero : ∀ (m : ℤ) (hm : (n - 1) + 1 = m),
        (fibCompIncl f₁ g₁).mapH m ((fib f₁).H_equiv hm (fibCompConnecting f₁ g₁ (n - 1) y₁)) = 0 := by
      intro m hm; subst hm
      exact (fibComp_exact_at_left f₁ g₁ (n - 1) _).mpr ⟨y₁, rfl⟩
    exact hzero n hn
  · -- Surjectivity
    intro z₂
    obtain ⟨y₁, hy₁⟩ := (hR n).2 ((fibCompMap f₂ g₂).mapH n z₂)
    have hC2 : pL.mapH (n + 1) (fibCompConnecting f₁ g₁ n y₁) = 0 := by
      have := LinearMap.congr_fun (hsqC n) y₁
      simp only [LinearMap.comp_apply] at this
      rw [this, hy₁]
      exact (fibComp_exact_at_right f₂ g₂ n _).mpr ⟨z₂, rfl⟩
    have hC1 : fibCompConnecting f₁ g₁ n y₁ = 0 := (hL (n + 1)).1 (hC2.trans (map_zero _).symm)
    obtain ⟨z₁, hz₁⟩ := (fibComp_exact_at_right f₁ g₁ n y₁).mp hC1
    have hdiff : (fibCompMap f₂ g₂).mapH n (z₂ - pM.mapH n z₁) = 0 := by
      rw [map_sub]
      have := LinearMap.congr_fun (hsqM n) z₁
      simp only [LinearMap.comp_apply] at this
      rw [this, hz₁, hy₁, sub_self]
    obtain ⟨x₂, hx₂⟩ := (fibComp_exact_at_mid f₂ g₂ n _).mp hdiff
    obtain ⟨x₁, hx₁⟩ := (hL n).2 x₂
    refine ⟨z₁ + (fibCompIncl f₁ g₁).mapH n x₁, ?_⟩
    rw [map_add]
    have := LinearMap.congr_fun (hsqI n) x₁
    simp only [LinearMap.comp_apply] at this
    rw [← this, hx₁, hx₂, add_sub_cancel]

/-- If `H^n(Fib f) = 0` and `H^{n+1}(Fib f) = 0`, then `fibCompMap f g` is bijective in degree `n`. -/
lemma fibCompMap_bijective_of_fib_vanish {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (h0 : Subsingleton ((fib f).H n)) (h1 : Subsingleton ((fib f).H (n + 1))) :
    Function.Bijective ((fibCompMap f g).mapH n) := by
  refine ⟨?_, fibCompMap_surjective_of_fib_vanish f g n h1⟩
  intro x₁ x₂ hEq
  rw [← sub_eq_zero] at hEq ⊢
  rw [← map_sub] at hEq
  obtain ⟨y, hy⟩ := (fibComp_exact_at_mid f g n (x₁ - x₂)).mp hEq
  have hy0 : y = 0 := Subsingleton.elim _ _
  rw [← hy, hy0, map_zero]

/-- If `H^n(Fib (g ∘ f)) = 0` and `H^{n-1}(Fib g) = 0`, then `H^n(Fib f) = 0`. -/
lemma fib_vanish_of_comp_and_right {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (hmid : Subsingleton ((fib (g.comp f)).H n))
    (hright : Subsingleton ((fib g).H (n - 1))) :
    Subsingleton ((fib f).H n) := by
  refine ⟨fun x₁ x₂ => ?_⟩
  rw [← sub_eq_zero]
  set x := x₁ - x₂
  have h0 : (fibCompIncl f g).mapH n x = 0 := Subsingleton.elim _ _
  have hn : (n - 1) + 1 = n := sub_add_cancel n 1
  have haux : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (u : (fib f).H m),
      (fibCompIncl f g).mapH m u = 0 → u = 0 := by
    intro m hm u hu; subst hm
    obtain ⟨y, hy⟩ := (fibComp_exact_at_left f g (n - 1) u).mp hu
    have hy0 : y = 0 := Subsingleton.elim _ _
    rw [← hy, hy0, map_zero]
  exact haux n hn x h0

/-- If `H^n(Fib f) = 0` and `H^{n+1}(Fib f) = 0`, then `f.mapH n : H^n(A) → H^n(B)` is bijective! -/
lemma mapH_bijective_of_fib_vanish {A B : KComplex.{u, v} K}
    (f : KChainMap A B) (n : ℤ)
    (h0 : Subsingleton ((fib f).H n)) (h1 : Subsingleton ((fib f).H (n + 1))) :
    Function.Bijective (f.mapH n) := by
  constructor
  · intro a₁ a₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    obtain ⟨z, hz⟩ := (fib_exact_at_A f n (a₁ - a₂)).mp hEq
    have hz0 : z = 0 := Subsingleton.elim _ _
    rw [← hz, hz0, map_zero]
  · intro b
    have haux : ∀ (m : ℤ) (hm : m - 1 = n),
        Subsingleton ((fib f).H m) → ∃ a : A.H n, f.mapH n a = b := by
      intro m hm hsub; subst hm
      have hb0 : fibConnecting f m b = 0 := Subsingleton.elim _ _
      exact (fib_exact_at_B f m b).mp hb0
    exact haux (n + 1) (add_sub_cancel_right n 1) h1

end HomAlgProof

end KComplex

end HodgeComputer.CechDeRham

end

universe u v

theorem solution : HodgeComputer.CechDeRham.KComplex.SupportHomAlgBundle.{u, v} where
  kerToFib_isQuasiIso := fun {_} _ {_ _} φ h =>
    HodgeComputer.CechDeRham.KComplex.kerToFib_isQuasiIso φ h
  fibComp_exact_at_mid := fun {_} _ {_ _ _} f g n z =>
    HodgeComputer.CechDeRham.KComplex.fibComp_exact_at_mid f g n z
  fibComp_exact_at_right := fun {_} _ {_ _ _} f g n z =>
    HodgeComputer.CechDeRham.KComplex.fibComp_exact_at_right f g n z
  fibComp_exact_at_left := fun {_} _ {_ _ _} f g n z =>
    HodgeComputer.CechDeRham.KComplex.fibComp_exact_at_left f g n z
  fibComp_five_lemma := fun {_} _ {_ _ _ _ _ _} {_ _ _ _} pA pB pC hf hg _ qf qg =>
    HodgeComputer.CechDeRham.KComplex.fibComp_five_lemma pA pB pC hf hg qf qg
  fibCompMap_bijective_of_fib_vanish := fun {_} _ {_ _ _} f g n h0 h1 =>
    HodgeComputer.CechDeRham.KComplex.fibCompMap_bijective_of_fib_vanish f g n h0 h1
  fib_vanish_of_comp_and_right := fun {_} _ {_ _ _} f g n h0 h1 =>
    HodgeComputer.CechDeRham.KComplex.fib_vanish_of_comp_and_right f g n h0 h1
  mapH_bijective_of_fib_vanish := fun {_} _ {_ _} f n h0 h1 =>
    HodgeComputer.CechDeRham.KComplex.mapH_bijective_of_fib_vanish f n h0 h1
