-- Prove2me | solution 1 for Formalism.L2.Col.mhl_split_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:48:45.569416+00:00
-- url     : https://prove2.me/submissions/8f4bd59f-c0f1-433d-9413-a96355fbdde1

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_cd.hex_c5.Thm_Formalism_L2_Col_mhl_mem_heckeSet
import Theorems.hex_76.hex_33.Thm_Formalism_L2_Col_mhl_surj
import Theorems.hex_28.hex_2e.Thm_Formalism_L2_Col_mhlEta_off
import Theorems.hex_07.hex_57.Thm_Formalism_L2_Col_mhl_off_mul
import Theorems.hex_8b.hex_6d.Thm_Formalism_L2_Col_mhl_cosets_out
import Theorems.hex_c2.hex_e3.Thm_Formalism_L2_Col_decoOf_mul_mhlKv
import Theorems.hex_d8.hex_38.Thm_Formalism_L2_Col_mhl_inv_mul_mem
import Theorems.hex_b9.hex_d9.Thm_Formalism_L2_DIV_lc_stab_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
namespace Formalism.L2.Col
theorem _root_.solution (ST SG : Finset (Pl E)) (hov : IsOver v Pb)
    (hov2 : ∀ Q : Pl E, IsOver v Q → Q = Pb ∨ Q = conjPrime₂ Pb) (hST : ∀ Q ∈ ST, ¬ IsOver v Q) (hSG : ∀ Q ∈ SG, ¬ IsOver v Q)
    (hsp : conjPrime₂ Pb ≠ Pb) (hk : k ≤ n) (x : UAd hc n) :
    Set.BijOn (fun c : UAd hc n ⧸ mhlKv hc n v => decoOf ST SG ((x * c.out : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)))
      (mhlCosets hc v U k) ((decoOf ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).heckeSet (conjPrime₂ Pb).asIdeal k) := by
  have hKdeco : ∀ (y : UAd hc n) {κ : UAd hc n}, κ ∈ mhlKv hc n v →
      decoOf ST SG ((y * κ : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
        decoOf ST SG (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
    intro y κ hκ
    rw [Subgroup.coe_mul]
    exact decoOf_mul_mhlKv ST SG hST hSG _ hκ
  have hOff : ∀ {c : UAd hc n ⧸ mhlKv hc n v}, c ∈ mhlCosets hc v U k →
      ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → bc (prV (E := E) w) (c.out : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1 := by
    intro c hcS
    obtain ⟨κ₁, h₁, κ₂, h₂, e⟩ := mhl_cosets_out hc U k hcS
    rw [e]
    exact mhl_off_mul hc (mhl_off_mul hc h₁.1 (mhlEta_off hc U k)) h₂.1
  refine ⟨?_, ?_, ?_⟩
  · intro c hcS
    obtain ⟨κ₁, h₁, κ₂, h₂, e⟩ := mhl_cosets_out hc U k hcS
    show decoOf ST SG ((x * c.out : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ _
    rw [e, ← mul_assoc, ← mul_assoc, hKdeco _ h₂, ← hKdeco x h₁]
    exact mhl_mem_heckeSet hc U k ST SG hov hov2 hST hSG hk (x * κ₁)
  · intro c hcS c' hcS' h
    have hm := mhl_inv_mul_mem ST SG x c.out c'.out (hOff hcS) (hOff hcS') h
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
    exact QuotientGroup.eq.2 hm
  · intro d' hd'
    obtain ⟨κ, hκoff, hκS, hκd⟩ := mhl_surj hc U k ST SG hov hov2 hST hSG hsp hk x hd'
    have hκK : κ ∈ mhlKv hc n v := by
      refine ⟨hκoff, ?_⟩
      have hS := hκS
      rw [St_one] at hS
      exact Formalism.L2.DIV.lc_stab_loc v (stdLat E n) _ hS
    refine ⟨(QuotientGroup.mk (κ * mhlEta hc n v U.hπ0 k * 1) : UAd hc n ⧸ mhlKv hc n v),
      ⟨κ, hκK, 1, Subgroup.one_mem _, rfl⟩, ?_⟩
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (mhlKv hc n v) (κ * mhlEta hc n v U.hπ0 k * 1)
    show decoOf ST SG ((x * (QuotientGroup.mk (κ * mhlEta hc n v U.hπ0 k * 1) : UAd hc n ⧸ mhlKv hc n v).out : UAd hc n) :
      GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = d'
    rw [e, mul_one, ← mul_assoc, hKdeco _ h.2, ← mul_assoc]
    exact hκd
end Formalism.L2.Col
