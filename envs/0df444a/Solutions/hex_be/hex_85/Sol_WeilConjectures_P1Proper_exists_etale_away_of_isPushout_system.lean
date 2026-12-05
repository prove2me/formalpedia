-- Prove2me | solution 1 for WeilConjectures.P1Proper.exists_etale_away_of_isPushout_system
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:13.301168+00:00
-- url     : https://prove2.me/submissions/7d1646e4-dca4-4dac-a42b-7bcc046c099f

import Mathlib
import Definitions.hex_96.hex_12.Def_WeilConjectures_P1Proper_FlatnessModuloPowers
import Definitions.hex_10.hex_d8.Def_WeilConjectures_P1Proper_EtalenessModuloPowers1
import Definitions.hex_e7.hex_25.Def_WeilConjectures_P1Proper_EtalenessModuloPowers2
import Theorems.hex_3a.hex_8b.Thm_WeilConjectures_P1Proper_exists_ringEquiv_quotient_of_isPushout
import Theorems.hex_38.hex_22.Thm_WeilConjectures_P1Proper_flat_away_of_forall_flat_localization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.exists_etale_away_of_isPushout_system`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false

universe u

section PushoutSystem

/-- Étaleness away from an element from a compatible system of quotients -/
theorem _root_.solution {R₀ B C : CommRingCat.{u}} [IsNoetherianRing B]
    (a : R₀ ⟶ B) (φ : B ⟶ C) (hφ : φ.hom.FiniteType)
    (I₀ : Ideal R₀) (T : ℕ → CommRingCat.{u}) (t : ∀ n, R₀ ⟶ T n)
    (ht : ∀ n, Function.Surjective (t n).hom) (hker : ∀ n, RingHom.ker (t n).hom = I₀ ^ (n + 1))
    (Bn : ℕ → CommRingCat.{u}) (b : ∀ n, B ⟶ Bn n) (tb : ∀ n, T n ⟶ Bn n)
    (hB : ∀ n, IsPushout a (t n) (b n) (tb n))
    (Cn : ℕ → CommRingCat.{u}) (c : ∀ n, C ⟶ Cn n) (bc : ∀ n, Bn n ⟶ Cn n)
    (hC : ∀ n, IsPushout φ (b n) (c n) (bc n))
    (het : ∀ n, (bc n).hom.Etale)
    (q : Ideal C) [q.IsPrime] (hq : RingHom.ker (c 0).hom ≤ q) :
    ∃ s ∉ q, ((algebraMap C (Localization.Away s)).comp φ.hom).Etale := by
  let : Algebra B C := φ.hom.toAlgebra
  have : Algebra.FiniteType B C := hφ
  set J : Ideal B := I₀.map a.hom
  have hb : ∀ n, Function.Surjective (b n).hom ∧ RingHom.ker (b n).hom = J ^ (n + 1) := by
    intro n
    obtain ⟨h1, h2⟩ := surjective_and_ker_of_isPushout (hB n) (ht n)
    exact ⟨h1, by rw [h2, hker, Ideal.map_pow]⟩
  have hc : ∀ n, Function.Surjective (c n).hom ∧
      RingHom.ker (c n).hom = (J ^ (n + 1)).map (algebraMap B C) := by
    intro n
    obtain ⟨h1, h2⟩ := surjective_and_ker_of_isPushout (hC n) (hb n).1
    exact ⟨h1, by rw [h2, (hb n).2]; rfl⟩
  have het' : ∀ n, Algebra.Etale (B ⧸ J ^ (n + 1)) (C ⧸ (J ^ (n + 1)).map (algebraMap B C)) := by
    intro n
    let eB : B ⧸ J ^ (n + 1) ≃+* Bn n :=
      (Ideal.quotEquivOfEq (hb n).2.symm).trans (RingHom.quotientKerEquivOfSurjective (hb n).1)
    let eC : C ⧸ (J ^ (n + 1)).map (algebraMap B C) ≃+* Cn n :=
      (Ideal.quotEquivOfEq (hc n).2.symm).trans (RingHom.quotientKerEquivOfSurjective (hc n).1)
    have heq : algebraMap (B ⧸ J ^ (n + 1)) (C ⧸ (J ^ (n + 1)).map (algebraMap B C)) =
        eC.symm.toRingHom.comp ((bc n).hom.comp eB.toRingHom) := by
      ext x
      simp only [RingHom.coe_comp, Function.comp_apply]
      rw [eq_comm, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_eq]
      change (bc n).hom ((b n).hom x) = (c n).hom (φ.hom x)
      have := congrArg (fun f => f.hom x) (hC n).w
      simpa using this.symm
    rw [← RingHom.etale_algebraMap, heq]
    exact RingHom.Etale.respectsIso.1 _ _ (RingHom.Etale.respectsIso.2 _ _ (het n))
  have hflat : ∀ n : ℕ, Module.Flat (B ⧸ J ^ (n + 1)) (C ⧸ (J ^ (n + 1)).map (algebraMap B C)) :=
    fun n => by have := het' n; infer_instance
  have hunr : Algebra.FormallyUnramified (B ⧸ J) (C ⧸ J.map (algebraMap B C)) := by
    have := het' 0
    have h : Algebra.FormallyUnramified (B ⧸ J ^ (0 + 1))
        (C ⧸ (J ^ (0 + 1)).map (algebraMap B C)) := inferInstance
    rwa [zero_add, pow_one] at h
  have hq' : J.map (algebraMap B C) ≤ q := by
    rw [← pow_one J, ← zero_add 1, ← (hc 0).2]; exact hq
  obtain ⟨s, hs, hE⟩ := exists_etale_away_of_forall_flat_quotient J hflat hunr q hq'
  refine ⟨s, hs, ?_⟩
  rw [← RingHom.etale_algebraMap] at hE
  convert hE using 1
  exact (IsScalarTower.algebraMap_eq B C (Localization.Away s)).symm

end PushoutSystem

end WeilConjectures.P1Proper
end

end
