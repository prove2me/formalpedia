-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.frobEig_wdOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:10:23.459416+00:00
-- url     : https://prove2.me/submissions/2de64530-4ce5-4558-a5d1-06bbf2dbaddb

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_d7.hex_bf.Thm_GlobalTheory_WeilDeligne_charPol_wdOf
import Theorems.hex_f6.hex_5a.Thm_GlobalTheory_WeilDeligne_MonodromyThm_isFrob_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_bb.Thm_GlobalTheory_WeilDeligne_IsMonodromy_charPol_wdOf
import Theorems.hex_2f.hex_0d.Thm_GlobalTheory_WeilDeligne_WD_charPol_eq_prod
import Theorems.hex_1e.hex_c1.Thm_GlobalTheory_WeilDeligne_WD_eig_eq_frobEig
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
open MonodromyThm
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {r : G E Ω →* GL n (Qbar l)}
variable (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ι : Qbar l ≃+* ℂ)
  (hr : Continuous fun g => (r g : Matrix n n (Qbar l)))
include hr
namespace GlobalTheory.WeilDeligne
theorem _root_.solution (hu : (wdOf h hl ι r).unr) {B : ValuationSubring Ω} {σ : G E Ω}
    (hB : IsPlaceOver B w) (hσ : IsFrob B (normV w) σ) :
    (r σ : Matrix n n (Qbar l)).charpoly.map ι.toRingHom =
      (((wdOf h hl ι r).frobEig).map fun α => X - C α).prod := by
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_isPlaceOver h hB
  have h1 := isFrob_conj hσ
  rw [← WD.eig_eq_frobEig hu (φ := ⟨_, mem_Weil_of_isFrob h h1⟩) (deg_eq_one_iff.mpr h1),
    ← WD.charPol_eq_prod, charPol_wdOf hl ι hr]
  congr 1
  show _ = ((r (g⁻¹ * σ * g) : GL n (Qbar l)) : Matrix n n (Qbar l)).charpoly
  rw [map_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Units.val_mul, ← map_mul,
    mul_inv_cancel_left]
end GlobalTheory.WeilDeligne
