-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.Hyp.locG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:43:07.336578+00:00
-- url     : https://prove2.me/submissions/fda812a2-103a-4b86-925a-2ec68d53d17f

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
import Theorems.hex_0b.hex_55.Thm_GlobalTheory_KFormsCmp_Hyp_topLev
import Theorems.hex_00.hex_4b.Thm_GlobalTheory_KFormsCmp_Hyp_top_inv
import Theorems.hex_36.hex_af.Thm_GlobalTheory_KFormsCmp_Hyp_top_glint
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_KFormsCmp_Hyp_mem_topK
import Theorems.hex_ec.hex_9a.Thm_GlobalTheory_KFormsCmp_Hyp_mem_prC
import Theorems.hex_bb.hex_d0.Thm_GlobalTheory_KFormsCmp_mulVec_inv
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
  (abelian₂ : HeightOneSpectrum (𝓞 T.X.E) → Submodule (𝓞 T.X.E) (Sp T.X.E (AmbientLatticeAvoidance.rkTop D.R)))
  (dep : HeightOneSpectrum (𝓞 T.X.E) → ℕ)
variable {T abelian₂ dep}
namespace GlobalTheory.KFormsCmp
namespace Hyp
theorem _root_.solution (H : Hyp T) (hS : TopSame T abelian₂ dep) {i : ℕ} {b : Option (T.L.β i)} (hb : b = none → i = D.R.m)
    (w : T.Pr.vGs) (h : GL (Fin (D.R.N i)) (𝓞 T.X.E ⧸ w.1.asIdeal)) {κ : T.AutX i}
    (hκ : κ ∈ GLint T.X.E (D.R.N i) w.1)
    (hr : ∀ x ∈ stdAt T.X.E (D.R.N i) w.1, redV w.1 x = h.1.mulVec (redV w.1 (κ x))) :
    (∀ z, LocG T abelian₂ dep i b w h z → ∃ v, LocB T i b (inG T w) κ v ∧ v * z = 1) ∧
      ∀ v, LocB T i b (inG T w) κ v → ∃ z, LocG T abelian₂ dep i b w h z ∧ v * z = 1 := by
  have hr' : ∀ x ∈ stdAt T.X.E (D.R.N i) w.1, redV w.1 (κ x) = (h⁻¹).1.mulVec (redV w.1 x) :=
    fun x hx => mulVec_inv h (hr x hx)
  cases b with
  | some al =>
    have key : ∀ (hh : h ∈ (T.L.levG i al w).H) (r : AutY T.X D.R i),
        r ∈ Loc.Cbe (Jat (Pr := T.Pr) T.cst.sharp i w.1) (T.L.h i al (inG T w)) →
        (∀ x, r (Loc.inX T.X.E (D.R.N i) (cOf D.R i) x) = Loc.inX T.X.E (D.R.N i) (cOf D.R i) (κ x)) →
        chiInv T.Ch T.sel T.xi T.cst i (inG T w) (T.L.h i al (inG T w)) r *
          (((T.L.levG i al w).lam ⟨h, hh⟩ : T.X.Kˣ) : T.X.K) = 1 := fun hh r h1 h2 => by
      rw [← H.hL.chrG i al w (⟨h, hh⟩ : (T.L.levG i al w).H)⁻¹ κ r h1 h2 hr', ← Units.val_mul, ← map_mul,
        inv_mul_cancel, map_one, Units.val_one]
    constructor
    · rintro z ⟨hh, rfl⟩
      obtain ⟨g, hg, hgr⟩ := (H.hL.grpG i al w h⁻¹).1 (inv_mem hh)
      have hgi : g ∈ GLint T.X.E (D.R.N i) w.1 := H.hL.int i al (inG T w) hg
      have hk : κ * g⁻¹ ∈ prCat (Pr := T.Pr) T.cst.sharp i w.1 (T.L.h i al (inG T w)) :=
        H.mem_prC al (P := inG T w) w.2 (mul_mem hκ (inv_mem hgi)) fun x hx => by
          have hx' : g⁻¹ x ∈ stdAt T.X.E (D.R.N i) w.1 := (inv_mem hgi x).2 hx
          show redV w.1 (κ (g⁻¹ x)) = _
          rw [hr' _ hx', ← hgr _ hx', show g (g⁻¹ x) = x from g.apply_symm_apply x]
      have hκ' := mul_mem hk hg
      rw [inv_mul_cancel_right] at hκ'
      obtain ⟨r, h1, h2⟩ := hκ'
      exact ⟨_, ⟨r, ⟨h1, h2⟩, rfl⟩, key hh r h1 h2⟩
    · rintro v ⟨r, ⟨h1, h2⟩, rfl⟩
      have hh : h ∈ (T.L.levG i al w).H := inv_mem_iff.1 ((H.hL.grpG i al w h⁻¹).2 ⟨κ, ⟨r, h1, h2⟩, hr'⟩)
      exact ⟨_, ⟨hh, rfl⟩, key hh r h1 h2⟩
  | none =>
    obtain rfl := hb rfl
    constructor
    · rintro z ⟨κ₀, h1, h2⟩
      replace h1 := (H.topLev hS (inG T w) κ₀ z).1 h1
      have hk : κ₀ * κ ∈ topK T D.R.m (inG T w) :=
        H.mem_topK (P := inG T w) w.2 (mul_mem (H.top_glint (P := inG T w) w.2 h1) hκ) fun x hx => by
          show redV w.1 (κ₀ (κ x)) = _
          rw [h2 _ ((hκ x).2 hx), ← hr x hx]
      obtain ⟨v, h3, h4⟩ := H.top_inv h1 hk
      rw [inv_mul_cancel_left] at h3
      exact ⟨v, h3, by rw [mul_comm, h4]⟩
    · intro v h1
      obtain ⟨z, h3, h4⟩ := H.top_inv h1 (one_mem _)
      rw [mul_one] at h3
      refine ⟨z, ⟨κ⁻¹, (H.topLev hS (inG T w) _ z).2 h3, fun x hx => ?_⟩, h4⟩
      rw [hr _ ((inv_mem hκ x).2 hx), show κ (κ⁻¹ x) = x from κ.apply_symm_apply x]
end Hyp
end GlobalTheory.KFormsCmp
