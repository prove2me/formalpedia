-- Prove2me | solution 1 for GlobalTheory.K5.TopGeo.coker_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:37:20.518266+00:00
-- url     : https://prove2.me/submissions/b54eea24-7e68-4831-8b64-a69702f8284c

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_45.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTopologicalGeneratorTauTowerStatement
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisDenseTauPowMulFixingQRootsStatement
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricH1ZetaSubOneKillsStatement
import Definitions.hex_87.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteLevelApproxOfGeometricInvariantModPoStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerIntegerDecompositionByTauStatement
import Definitions.hex_aa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisCoboundaryCongZeroModPrimePowStatement
import Definitions.hex_d3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleTwistedCoboundary
import Theorems.hex_c6.hex_50.Thm_GlobalTheory_K5_TopGeo_isInt_map
import Theorems.hex_1f.hex_5f.Thm_GlobalTheory_K5_TopGeo_cong_refl
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_K5_TopGeo_cong_symm
import Theorems.hex_fb.hex_0f.Thm_GlobalTheory_K5_TopGeo_cong_trans
import Theorems.hex_1d.hex_44.Thm_GlobalTheory_K5_TopGeo_cong_add
import Theorems.hex_97.hex_4e.Thm_GlobalTheory_K5_TopGeo_cong_sub
import Theorems.hex_aa.hex_e3.Thm_GlobalTheory_K5_TopGeo_cong_mul_left
import Theorems.hex_63.hex_94.Thm_GlobalTheory_K5_TopGeo_cong_map
import Theorems.hex_03.hex_4f.Thm_GlobalTheory_K5_TopGeo_cong_congr
import Theorems.hex_c1.hex_87.Thm_P2M_GlobalTheory_K5_TopGeo_cong_of_eq__76ee36aca102
import Theorems.hex_38.hex_c9.Thm_GlobalTheory_K5_TopGeo_fix_pi
import Theorems.hex_4c.hex_70.Thm_GlobalTheory_K5_TopGeo_isInt_pi
import Theorems.hex_18.hex_e3.Thm_GlobalTheory_K5_TopGeo_p_eq
import Theorems.hex_5b.hex_df.Thm_GlobalTheory_K5_TopGeo_kum_eq
import Theorems.hex_b6.hex_d6.Thm_GlobalTheory_K5_TopGeo_kum_add
import Theorems.hex_b4.hex_0f.Thm_GlobalTheory_K5_TopGeo_cong_val_add
import Theorems.hex_e9.hex_96.Thm_GlobalTheory_K5_TopGeo_mem_Hi
import Theorems.hex_64.hex_c1.Thm_GlobalTheory_K5_TopGeo_mem_HN_of
import Theorems.hex_7e.hex_07.Thm_GlobalTheory_K5_TopGeo_kum_Hi
import Theorems.hex_e5.hex_57.Thm_GlobalTheory_K5_TopGeo_kum_tau
import Theorems.hex_ce.hex_1b.Thm_GlobalTheory_K5_TopGeo_conj_Hi
import Theorems.hex_3d.hex_07.Thm_GlobalTheory_K5_TopGeo_L_tau
import Theorems.hex_4c.hex_a1.Thm_GlobalTheory_K5_TopGeo_L_dense
import Theorems.hex_51.hex_62.Thm_GlobalTheory_K5_TopGeo_L_tate
import Theorems.hex_d8.hex_53.Thm_GlobalTheory_K5_TopGeo_L_inv
import Theorems.hex_e0.hex_15.Thm_GlobalTheory_K5_TopGeo_L_decomp
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a8.hex_eb.Thm_GlobalTheory_K5_Basic_cong_add
import Theorems.hex_8c.hex_2b.Thm_GlobalTheory_K5_Basic_cong_refl
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_K5_Basic_cong_sub
import Theorems.hex_96.hex_bc.Thm_GlobalTheory_K5_Basic_cong_symm
import Theorems.hex_c1.hex_30.Thm_GlobalTheory_K5_Basic_cong_trans
import Theorems.hex_16.hex_28.Thm_P2M_GlobalTheory_K5_TateGeo_cong_of_eq__e990c4457753
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TopGeo
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.TopGeo
theorem _root_.solution (hp : p ≠ 2) (hΩ : IsClo p Ω) (T : Tower p Ω) (k : ℕ) (hk : 1 ≤ k)
    (κ : Gal p Ω → ZMod (p ^ k)) (hκ : IsKum T k (Ggeo p Ω) (T.qq k) κ)
    (a : Gal p Ω → Ω) (ha : IntegralLocallyConstCochainModPow k (Ggeo p Ω) a)
    (hcoc : ∀ g ∈ Ggeo p Ω, ∀ h ∈ Ggeo p Ω, Cong p k (a (g * h)) (a g + g (a h))) :
    ∃ o : Ω, IsInt p o ∧ (∀ g ∈ Ggeo p Ω, g o = o) ∧ ∃ X : Ω, IsInt p X ∧
      ∀ g ∈ Ggeo p Ω, Cong p k ((p : Ω) ^ 3 * a g - o * ((κ g).val : Ω)) (g X - X) := by
  have hπ := isInt_pi (p := p) T
  set π : Ω := T.ζ 1 - 1 with hπdef

  have haHi : IntegralLocallyConstCochainModPow k (Ggeo p Ω ⊓ ⨅ n, Gn T n) a :=
    ⟨fun g hg => ha.1 g (mem_Hi hg).1, fun g hg => by
      obtain ⟨S, hS⟩ := ha.2 g (mem_Hi hg).1
      exact ⟨S, fun h hh hS' => hS h (mem_Hi hh).1 hS'⟩⟩
  obtain ⟨x1, hx1, hx1c⟩ := L_tate p hp Ω hΩ T k 1 le_rfl a haHi
    (fun g hg h hh => hcoc g (mem_Hi hg).1 h (mem_Hi hh).1)
  obtain ⟨τ, hτG, hτq⟩ := L_tau p hp Ω hΩ T
  set a1 : Gal p Ω → Ω := fun g => π * a g - (g x1 - x1) with ha1
  have a1coc : ∀ g ∈ Ggeo p Ω, ∀ h ∈ Ggeo p Ω, Cong p k (a1 (g * h)) (a1 g + g (a1 h)) := by
    intro g hg h hh
    have e : a1 g + g (a1 h) = π * (a g + g (a h)) - (g (h x1) - x1) := by
      simp only [ha1, map_sub, map_mul, hπdef, fix_pi T hg]; ring
    rw [e]
    exact cong_congr (by simp [ha1, AlgEquiv.mul_apply]) rfl
      (cong_sub (cong_mul_left hπ (hcoc g hg h hh)) (cong_refl k _))
  have a1Hi : ∀ h ∈ Ggeo p Ω ⊓ ⨅ n, Gn T n, Cong p k (a1 h) 0 :=
    fun h hh => cong_congr rfl (sub_self _) (cong_sub (hx1c h hh) (cong_refl k (h x1 - x1)))
  have isInt_a1 : ∀ g ∈ Ggeo p Ω, IsInt p (a1 g) := fun g hg =>
    (hπ.mul (ha.1 g hg)).sub ((isInt_map g hx1).sub hx1)

  set z := a1 τ with hz
  have hzInt : IsInt p z := isInt_a1 τ hτG
  have hzinv : ∀ h ∈ Ggeo p Ω ⊓ ⨅ n, Gn T n, Cong p k (h z) z := by
    intro h hh
    have hG := (mem_Hi hh).1
    have h' := conj_Hi T hτG hτq hh
    have e1 : Cong p k (a1 (h * τ)) (h z) :=
      cong_trans (a1coc h hG τ hτG) (cong_congr rfl (zero_add _) (cong_add (a1Hi h hh) (cong_refl k _)))
    have e2 : Cong p k (a1 (τ * (τ⁻¹ * h * τ))) z :=
      cong_trans (a1coc τ hτG _ (mem_Hi h').1)
        (cong_congr rfl (by rw [map_zero, add_zero]) (cong_add (cong_refl k z) (cong_map τ (a1Hi _ h'))))
    have e3 : τ * (τ⁻¹ * h * τ) = h * τ := by group
    rw [e3] at e2
    exact cong_trans (cong_symm e1) e2
  obtain ⟨y, hy, ⟨N, hyN⟩, hyc⟩ := L_inv p hp Ω hΩ T k 1 le_rfl z hzInt hzinv
  obtain ⟨o, w, ho, hoG, hw, hwN, hdec⟩ := L_decomp p hp Ω hΩ T τ hτG hτq N y hy hyN
  have hpo : IsInt p (π * o) := hπ.mul ho
  set b : Gal p Ω → Ω := fun g => π ^ 2 * a1 g - (g w - w) - π * o * ((κ g).val : Ω) with hb
  have bcoc : ∀ g ∈ Ggeo p Ω, ∀ h ∈ Ggeo p Ω, Cong p k (b (g * h)) (b g + g (b h)) := by
    intro g hg h hh
    have e : b g + g (b h) = π ^ 2 * (a1 g + g (a1 h)) - (g (h w) - w) -
        (π * o * ((κ g).val : Ω) + π * o * ((κ h).val : Ω)) := by
      simp only [hb, map_sub, map_mul, map_pow, map_natCast, hπdef, fix_pi T hg, hoG g hg]; ring
    rw [e]
    refine cong_sub (cong_sub (cong_mul_left (hπ.pow 2) (a1coc g hg h hh)) (cong_of_eq' ?_)) ?_
    · simp [AlgEquiv.mul_apply]
    · rw [kum_add T hκ hg hh]; exact cong_val_add _ _ hpo
  have bHi : ∀ h ∈ Ggeo p Ω ⊓ ⨅ n, Gn T n, Cong p k (b h) 0 := by
    intro h hh
    have hw' : h w = w := hwN h (mem_HN_of hh N)
    have := cong_mul_left (hπ.pow 2) (a1Hi h hh)
    refine cong_congr ?_ (by ring) this
    simp [hb, hw', kum_Hi T hκ hh]
  have bτ : Cong p k (b τ) 0 := by
    have h1 : Cong p k (π ^ 2 * z) (π * o + (τ w - w)) := by
      rw [← hdec]; exact cong_congr (by ring) rfl (cong_mul_left hπ hyc)
    have := cong_sub h1 (cong_refl k ((τ w - w) + π * o))
    refine cong_congr ?_ (by ring) this
    simp only [hb, kum_tau T hk hκ hτG hτq, hz]; ring
  have bpow : ∀ s : ℕ, Cong p k (b (τ ^ s)) 0 := by
    intro s
    induction s with
    | zero => exact bHi 1 (one_mem _)
    | succ s ih =>
      rw [pow_succ]
      exact cong_trans (bcoc _ (pow_mem hτG s) τ hτG)
        (cong_congr rfl (by rw [map_zero, add_zero]) (cong_add ih (cong_map _ bτ)))
  have bG : ∀ g ∈ Ggeo p Ω, Cong p k (b g) 0 := by
    classical
    intro g hg
    obtain ⟨S, hS⟩ := ha.2 g hg
    obtain ⟨s, h, hh, hag⟩ := L_dense p hp Ω hΩ T τ hτG hτq g hg (insert x1 (insert w (insert (T.qq k) S)))
    have hg' : τ ^ s * h ∈ Ggeo p Ω := mul_mem (pow_mem hτG s) (mem_Hi hh).1
    have e0 : Cong p k (b (τ ^ s * h)) 0 :=
      cong_trans (bcoc _ (pow_mem hτG s) h (mem_Hi hh).1)
        (cong_congr rfl (by rw [map_zero, add_zero]) (cong_add (bpow s) (cong_map _ (bHi h hh))))
    have hx1' := hag x1 (by simp)
    have hw' := hag w (by simp)
    have hq' := hag (T.qq k) (by simp)
    have ha' := hS _ hg' (fun x hx => hag x (by simp [hx]))
    have hκ' : κ (τ ^ s * h) = κ g := kum_eq T hκ hg' (κ g) (by rw [hq']; exact hκ g hg)
    have e1 : Cong p k (b (τ ^ s * h)) (b g) := by
      simp only [hb, ha1, hx1', hw', hκ']
      exact cong_sub (cong_sub (cong_mul_left (hπ.pow 2)
        (cong_sub (cong_mul_left hπ ha') (cong_refl k _))) (cong_refl k _)) (cong_refl k _)
    exact cong_trans (cong_symm e1) e0

  obtain ⟨r, hr, hrG, hpr⟩ := p_eq (p := p) T
  refine ⟨r ^ 3 * (π * o), (hr.pow 3).mul hpo, fun g hg => ?_, r ^ 3 * (π ^ 2 * x1 + w),
    (hr.pow 3).mul ((hπ.pow 2).mul hx1 |>.add hw), fun g hg => ?_⟩
  · simp only [map_mul, map_pow, hrG g hg, hπdef, fix_pi T hg, hoG g hg]
  · have := cong_mul_left (hr.pow 3) (bG g hg)
    have e := cong_add this (cong_refl k (g (r ^ 3 * (π ^ 2 * x1 + w)) - r ^ 3 * (π ^ 2 * x1 + w)))
    refine cong_congr ?_ (by ring) e
    simp only [hb, ha1, map_mul, map_pow, map_add, hrG g hg, hπdef, fix_pi T hg, hpr]
    ring
end GlobalTheory.K5.TopGeo
