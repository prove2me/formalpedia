-- Prove2me | solution 1 for GlobalTheory.Dict.poisson_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:03:24.571974+00:00
-- url     : https://prove2.me/submissions/097cd538-7e64-483e-9ba7-5fbe655268aa

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_42.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FourierTranslatesVacuumRootsLevelPoints
import Theorems.hex_c3.hex_91.Thm_GlobalTheory_Dict_Poisson_fourier_of_reps
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_Dict_Poisson_exists_of_mem_smul
import Theorems.hex_19.hex_07.Thm_GlobalTheory_Dict_Poisson_exists_of_mem_inter
import Theorems.hex_e6.hex_7b.Thm_GlobalTheory_Dict_Poisson_half_mem
import Theorems.hex_66.hex_99.Thm_P2M_GlobalTheory_Dict_Poisson_half_mem__cb2ea63c650b
import Theorems.hex_61.hex_89.Thm_GlobalTheory_Dict_Poisson_two_half
import Theorems.hex_4e.hex_43.Thm_GlobalTheory_Dict_Poisson_rows_of_mem
import Theorems.hex_4a.hex_3d.Thm_GlobalTheory_Dict_Poisson_exists_rows
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_Dict_Poisson_conjI_Mfr
import Theorems.hex_f8.hex_97.Thm_GlobalTheory_Dict_Poisson_M_mem
import Theorems.hex_15.hex_97.Thm_GlobalTheory_Dict_Poisson_selfD_shift
import Theorems.hex_52.hex_db.Thm_GlobalTheory_SW_TensLat_tens_selfDual_semichar_index
import Theorems.hex_9d.hex_2c.Thm_GlobalTheory_SW_TensVac_Good_eps_two
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.Dict
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (r g : ℕ) (X : Data E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ w : E, IsIntegral ℤ w → w + cc w = 1 → ∀ (L : Lt E r) (mk : Dw.La →ₗ[𝓞 E] (Fin r → E)), SelfD X L → IsMark l L mk → ∀ Λ ∈ Vset E n l.M, ∀ N : ℕ, NOK Λ N l.M → ∀ Y : (Fin n → LevQ Dw l) → Matrix (Fin n) (Fin r) E, IsRoots l L mk N Y → ∀ p : TF n g, IsSB p → (∀ u ∈ tens Λ L, epsW X w u • heisG X bas u p = p) → ∀ u ∈ tens Λ ((Ideal.span {2} * conjI (Mfr l)) • L), ∑ᶠ q, cexp (-(2 * Real.pi * I * ((∑ b, EF X (u b) (Y q b) : ℚ) : ℂ))) • heisG X bas (Y q) p = ((Nat.card (Fin n → LevQ Dw l) : ℕ) : ℂ) • heisG X bas u (projA X bas w (tens Λ (idq (Mfr l) (conjI (Mfr l)) L)) p) := by
  intro E _ _ _ H Dw l r g X bas idx n hs hn w hw hw1 L mk hL hmk Λ hΛ N hNOK Y hY p hp hfix u hu
  classical
  have hQ : conjI (Mfr l) = l.Mb := GlobalTheory.Dict.Poisson.conjI_Mfr l
  rw [hQ] at hu ⊢
  have hMP : (l.M : 𝓞 E) ∈ Mfr l := (GlobalTheory.Dict.Poisson.M_mem l).1
  have hMQ : (l.M : 𝓞 E) ∈ l.Mb := (GlobalTheory.Dict.Poisson.M_mem l).2
  have hc : l.Mb ⊔ Mfr l = ⊤ := l.coprime
  have hprod : l.Mb * Mfr l = Ideal.span {(l.M : 𝓞 E)} := l.prod
  have hM0 : (l.M : E) ≠ 0 := Nat.cast_ne_zero.2 (by have := l.three_le; omega)
  have hMs : ∀ x ∈ L, (l.M : E) • x ∈ L := fun x hx => by
    rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hx _
  obtain ⟨-, hMN, hNle⟩ := hNOK
  have hN : ∀ v ∈ stdL E n, (N : E) • v ∈ Λ := by
    intro v hv
    have hv' : v ∈ Formalism.L2.Pj.stdLat E n := by
      refine (Submodule.span_le.2 ?_) hv
      rintro _ ⟨a, rfl⟩
      show Pi.single a 1 ∈ Submodule.pi Set.univ fun _ => (1 : Submodule (𝓞 E) E)
      rw [Submodule.mem_pi]
      intro j _
      by_cases h : j = a
      · subst h; rw [Pi.single_eq_same]; exact Submodule.one_le.1 le_rfl
      · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _
    have h1 : (N : 𝓞 E) • v ∈ Ideal.span {(N : 𝓞 E)} • Formalism.L2.Pj.stdLat E n :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hv'
    have h2 : (N : 𝓞 E) • v ∈ Λ ⊓ Formalism.L2.Pj.stdLat E n := hNle h1
    have h3 := (Submodule.mem_inf.1 h2).1
    rwa [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul E] at h3
  have hA : GlobalTheory.SW.TensVac.Good X w (tens Λ L) := by
    have h := GlobalTheory.SW.TensLat.tens_selfDual_semichar_index E r X g bas idx n hs hn w hw hw1 L hL
      l.M Λ hΛ
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hL' := GlobalTheory.Dict.Poisson.selfD_shift l hL
  rw [hQ] at hL'
  have hA' : GlobalTheory.SW.TensVac.Good X w (tens Λ (idq (Mfr l) l.Mb L)) := by
    have h := GlobalTheory.SW.TensLat.tens_selfDual_semichar_index E r X g bas idx n hs hn w hw hw1 _ hL'
      l.M Λ hΛ
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hcoord : ∀ q, (2 : E)⁻¹ • Y q ∈ tens Λ (idq (Mfr l) l.Mb L) := by
    intro q
    refine GlobalTheory.Dict.Poisson.half_mem hΛ l.odd hMP hMQ hc hMN hN (fun k b hb => ?_)
      (fun k => (hY q k).2)
    obtain ⟨a, ha, -, hya⟩ := (hY q k).1
    obtain ⟨c, -, hc'⟩ := GlobalTheory.Dict.Poisson.exists_of_mem_smul hprod ha hb
    have e1 : b • (((l.M : E)⁻¹) • mk a) = mk c := by
      rw [smul_comm, ← map_smul mk b a, hc', map_nsmul, ← Nat.cast_smul_eq_nsmul E, smul_smul,
        inv_mul_cancel₀ hM0, one_smul]
    have e : b • Y q k = b • (Y q k - ((l.M : E)⁻¹) • mk a) + mk c := by
      rw [smul_sub, e1, sub_add_cancel]
    rw [e]
    exact add_mem (L.smul_mem b hya) (hmk.mem c)
  have hYA' : ∀ q, Y q ∈ tens Λ (idq (Mfr l) l.Mb L) := fun q => by
    have h := nsmul_mem (hcoord q) 2
    rwa [GlobalTheory.Dict.Poisson.two_half] at h
  have hY1 : ∀ q, epsW X w (Y q) = 1 := fun q => by
    have h := GlobalTheory.SW.TensVac.Good.eps_two hs hA' (hcoord q)
    rwa [GlobalTheory.Dict.Poisson.two_half] at h
  have hu2 := GlobalTheory.Dict.Poisson.half_mem' hΛ hu
  have huA : u ∈ tens Λ L := by
    have h := nsmul_mem hu2 2
    rwa [GlobalTheory.Dict.Poisson.two_half] at h
  have hu1 : epsW X w u = 1 := by
    have h := GlobalTheory.SW.TensVac.Good.eps_two hs hA hu2
    rwa [GlobalTheory.Dict.Poisson.two_half] at h
  have hinj : ∀ q q', Y q - Y q' ∈ tens Λ L → q = q' := by
    intro q q' hd
    funext k
    obtain ⟨a, ha, hqa, hya⟩ := (hY q k).1
    obtain ⟨a', ha', hqa', hya'⟩ := (hY q' k).1
    have hML : (l.M : E) • (Y q - Y q') k ∈ L := by
      have e : (l.M : E) • (Y q k - Y q' k) = (l.M : E) • (Y q k - (l.M : E)⁻¹ • mk a) -
          (l.M : E) • (Y q' k - (l.M : E)⁻¹ • mk a') + (mk a - mk a') := by
        rw [smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hM0, one_smul,
          one_smul]
        abel
      rw [show (Y q - Y q') k = Y q k - Y q' k from rfl, e]
      exact add_mem (sub_mem (hMs _ hya) (hMs _ hya')) (sub_mem (hmk.mem a) (hmk.mem a'))
    have hrow := GlobalTheory.Dict.Poisson.rows_of_mem hΛ hd k hML
    have hz : (l.M : E)⁻¹ • mk a - (l.M : E)⁻¹ • mk a' ∈ L := by
      have e : (l.M : E)⁻¹ • mk a - (l.M : E)⁻¹ • mk a' =
          (Y q k - Y q' k) - (Y q k - (l.M : E)⁻¹ • mk a) + (Y q' k - (l.M : E)⁻¹ • mk a') := by
        abel
      rw [e]
      exact add_mem (sub_mem hrow hya) hya'
    obtain ⟨b', hb'⟩ := hmk.inj (a - a') (sub_mem ha ha') ⟨_, hz, by
      rw [map_sub, ← smul_sub, ← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ hM0,
        one_smul]⟩
    rw [← hqa, ← hqa']
    refine (Submodule.Quotient.eq _).2 ?_
    rw [hb', ← Nat.cast_smul_eq_nsmul (𝓞 E)]
    exact Submodule.smul_mem_smul hMQ Submodule.mem_top
  have hsurj : ∀ y ∈ tens Λ (idq (Mfr l) l.Mb L), ∃ q, y - Y q ∈ tens Λ L := by
    intro y hy
    obtain ⟨y', hy'1, hy'2⟩ :=
      GlobalTheory.Dict.Poisson.exists_rows hΛ (by have := l.three_le; omega) hMQ hy
    choose a ha v hv hav using fun k => hmk.surj _ (hy'1 k)
    refine ⟨fun k => Submodule.Quotient.mk (a k), hy'2 _ (hYA' _) fun k => ?_⟩
    obtain ⟨a', ha', hqa', hya'⟩ := (hY (fun k => Submodule.Quotient.mk (a k)) k).1
    have hdiff : a' - a k ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La) := (Submodule.Quotient.eq _).1 hqa'
    obtain ⟨c, -, hc'⟩ := GlobalTheory.Dict.Poisson.exists_of_mem_inter hprod hc (sub_mem ha' (ha k)) hdiff
    have hy'k : y' k = (l.M : E)⁻¹ • mk (a k) + v k := by
      have h : (l.M : E)⁻¹ • ((l.M : E) • y' k) = (l.M : E)⁻¹ • (mk (a k) + l.M • v k) := by
        rw [hav k]
      rw [smul_smul, inv_mul_cancel₀ hM0, one_smul, smul_add, ← Nat.cast_smul_eq_nsmul E, smul_smul,
        inv_mul_cancel₀ hM0, one_smul] at h
      exact h
    have e2 : (l.M : E)⁻¹ • mk a' = (l.M : E)⁻¹ • mk (a k) + mk c := by
      have h2 : a' = a k + l.M • c := by rw [← hc']; abel
      rw [h2, map_add, map_nsmul, smul_add, ← Nat.cast_smul_eq_nsmul E, smul_smul,
        inv_mul_cancel₀ hM0, one_smul]
    have e : Y (fun k => Submodule.Quotient.mk (a k)) k - y' k =
        (Y (fun k => Submodule.Quotient.mk (a k)) k - (l.M : E)⁻¹ • mk a') + mk c - v k := by
      rw [hy'k, e2]; abel
    rw [e]
    exact sub_mem (add_mem hya' (hmk.mem c)) (hv k)
  exact GlobalTheory.Dict.Poisson.fourier_of_reps idx hs hn hA hA' hp hfix Y hYA' hY1 hinj hsurj huA hu1
end GlobalTheory.Dict
