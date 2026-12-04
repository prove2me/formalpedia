-- Prove2me | solution 1 for GlobalTheory.MemLoc.PdEx.exists_abstract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:48:15.14315+00:00
-- url     : https://prove2.me/submissions/6913bd3c-2870-407c-984b-4f8acf7ba9ac

import Mathlib
import Definitions.hex_b3.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRealPD
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_83.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLawsStatement
import Definitions.hex_86.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcrisFrobeniusFixedFilZeroEqQpStatement
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisInvariantsBcrisEqMaxUnramified
import Definitions.hex_11.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRGaloisInvariantsEqFinExtStatement
import Definitions.hex_e3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjectiveStatement
import Definitions.hex_fb.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusSimpleRootsSectionUniqueEquivariantStatement
import Definitions.hex_6a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisGaloisActionFontaineTEqCyclotomicStatement
import Definitions.hex_c8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlusStatement
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFontaineTEqMulStatement
import Definitions.hex_f2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLawsStatement
import Definitions.hex_1c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConcretePeriodDatumPadicFiniteExtension
import Theorems.hex_db.hex_f4.Thm_GlobalTheory_MemLoc_PdEx_inc_coe
import Theorems.hex_cf.hex_30.Thm_GlobalTheory_MemLoc_PdEx_inc_sigK
import Theorems.hex_23.hex_9c.Thm_GlobalTheory_MemLoc_PdEx_finiteDimensional_maxUnramifiedSubfield
import Theorems.hex_6a.hex_05.Thm_GlobalTheory_MemLoc_PdEx_fix
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_e6.Thm_GlobalTheory_MemLoc_TAct_t_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PdEx
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.PdEx
theorem _root_.solution (R : LocRings l) (K : FinExt l)
    (sB : GQ l → R.B →+* R.B) (sD : GQ l → R.BdR →+* R.BdR) (φ : R.B →+* R.B) (ι : R.B →+* R.BdR)
    (F : ℤ → AddSubgroup R.BdR) (σ : ↥(MaximalUnramifiedExtension l) →ₐ[ℚ_[l]] ↥(MaximalUnramifiedExtension l)) (χ : GQ l →* ℤ_[l]ˣ) (t : R.B)
    (hσ : ∀ x : ↥(MaximalUnramifiedExtension l), (x : Om l) ∈ K.1 → ((σ x : ↥(MaximalUnramifiedExtension l)) : Om l) ∈ K.1)
    (sB_mul : ∀ g h x, sB (g * h) x = sB g (sB h x)) (sB_one : ∀ x, sB 1 x = x)
    (sD_mul : ∀ g h x, sD (g * h) x = sD g (sD h x)) (sD_one : ∀ x, sD 1 x = x)
    (sB_u : ∀ (g : GQ l) (c c' : ↥(MaximalUnramifiedExtension l)), g (c : Om l) = (c' : Om l) →
      sB g (algebraMap ↥(MaximalUnramifiedExtension l) R.B c) = algebraMap ↥(MaximalUnramifiedExtension l) R.B c')
    (sD_o : ∀ (g : GQ l) (x : Om l), sD g (algebraMap (Om l) R.BdR x) = algebraMap (Om l) R.BdR (g x))
    (invB : ∀ b, (∀ g ∈ GK K, sB g b = b) → ∃ c : ↥(MaximalUnramifiedExtension l), (c : Om l) ∈ K.1 ∧ algebraMap ↥(MaximalUnramifiedExtension l) R.B c = b)
    (invD : ∀ b, (∀ g ∈ GK K, sD g b = b) → ∃ y ∈ K.1, algebraMap (Om l) R.BdR y = b)
    (φ_inj : Function.Injective φ)
    (φ_u : ∀ c, φ (algebraMap ↥(MaximalUnramifiedExtension l) R.B c) = algebraMap ↥(MaximalUnramifiedExtension l) R.B (σ c))
    (φ_comm : ∀ g b, φ (sB g b) = sB g (φ b))
    (ι_u : ∀ c : ↥(MaximalUnramifiedExtension l), ι (algebraMap ↥(MaximalUnramifiedExtension l) R.B c) = algebraMap (Om l) R.BdR (c : Om l))
    (ι_inj : Function.Injective ι) (ι_comm : ∀ g b, ι (sB g b) = sD g (ι b))
    (F_o : ∀ x : Om l, algebraMap (Om l) R.BdR x ∈ F 0)
    (F_anti : ∀ a, F (a + 1) ≤ F a)
    (F_mul : ∀ a b x y, x ∈ F a → y ∈ F b → x * y ∈ F (a + b))
    (F_exh : ∀ x, ∃ a, x ∈ F a) (F_sep : ∀ x, (∀ a, x ∈ F a) → x = 0)
    (F_G : ∀ g a x, x ∈ F a → sD g x ∈ F a)
    (t_unit : IsUnit t)
    (t_act : ∀ g, sB g t = algebraMap ℚ_[l] R.B ((χ g : ℤ_[l]) : ℚ_[l]) * t)
    (t_φ : φ t = (l : R.B) * t) (t1 : ι t ∈ F 1) (t2 : ι t ∉ F 2)
    (fund : ∀ b, φ b = b → ι b ∈ F 0 → ∃ c : ℚ_[l], algebraMap ℚ_[l] R.B c = b) :
    ∃ PD : WeaklyAdmissibleFiltrations.PeriodData ↥(GK K) ℚ_[l] ↥(K0 K) ↥K.1 R.B R.BdR,
      PD.p = l ∧ (∀ g b, PD.actB g b = sB g b) ∧ (∀ g b, PD.actdR g b = sD g b) ∧ (∀ b, PD.φ b = φ b) ∧
      (∀ b, PD.ι b = ι b) ∧ PD.t = t ∧ (∀ g, ((PD.χ g : ℚ_[l]ˣ) : ℚ_[l]) = ((χ (g : GQ l) : ℤ_[l]) : ℚ_[l])) ∧
      (∀ a x, x ∈ PD.Fil a ↔ x ∈ F a) ∧
      ∀ (x : ↥(K0 K)) (c : ↥(MaximalUnramifiedExtension l)), (c : Om l) = (x : Om l) →
        ((PD.σ x : ↥(K0 K)) : Om l) = ((σ c : ↥(MaximalUnramifiedExtension l)) : Om l) := by
  have aB : ∀ c : ↥(K0 K), algebraMap ↥(K0 K) R.B c = algebraMap ↥(MaximalUnramifiedExtension l) R.B (inc K c) := fun _ => rfl
  have aD : ∀ c : ↥K.1, algebraMap ↥K.1 R.BdR c = algebraMap (Om l) R.BdR (c : Om l) := fun _ => rfl
  have aD0 : ∀ c : ↥(K0 K), algebraMap ↥(K0 K) R.BdR c = algebraMap (Om l) R.BdR (c : Om l) := fun _ => rfl
  have aQ : ∀ c : ℚ_[l], algebraMap ℚ_[l] R.B c = algebraMap ↥(MaximalUnramifiedExtension l) R.B (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) c) :=
    fun c => IsScalarTower.algebraMap_apply _ _ _ c
  haveI := finiteDimensional_maxUnramifiedSubfield K
  refine ⟨{
    p := l
    hp := Fact.out
    finK₀ := finiteDimensional_maxUnramifiedSubfield K
    finK := K.2
    σ := sigK K σ hσ
    σ_bij := AlgHom.bijective _
    actB := actOf (fun g : ↥(GK K) => sB g) (fun g h x => sB_mul g h x) (fun x => sB_one x)
      (fun g c => by rw [aB]; exact sB_u g _ _ (fix K g _ c.2.1))
    invB := fun b hb => by
      obtain ⟨c, hc, e⟩ := invB b fun g hg => hb ⟨g, hg⟩
      exact ⟨⟨c, hc, c.2⟩, e⟩
    φ := AlgHom.mk φ fun c => by
      change φ _ = _
      rw [aQ, φ_u, AlgHom.commutes]
    φ_inj := φ_inj
    φ_K₀ := fun c => by
      change φ _ = _
      rw [aB, aB, φ_u, inc_sigK]
    φ_comm := fun g b => φ_comm g b
    actdR := actOf (fun g : ↥(GK K) => sD g) (fun g h x => sD_mul g h x) (fun x => sD_one x)
      (fun g c => by rw [aD, sD_o, fix K g _ c.2])
    invdR := fun b hb => by
      obtain ⟨c, hc, e⟩ := invD b fun g hg => hb ⟨g, hg⟩
      exact ⟨⟨c, hc⟩, e⟩
    ι := AlgHom.mk ι fun c => by
      change ι _ = _
      rw [aB, aD0, ι_u, inc_coe]
    ι_inj := ι_inj
    ι_comm := fun g b => ι_comm g b
    Fil := fun a =>
      { carrier := F a
        add_mem' := fun hx hy => (F a).add_mem hx hy
        zero_mem' := (F a).zero_mem
        smul_mem' := fun c x hx => by
          have := F_mul 0 a _ _ (F_o (c : Om l)) hx
          rw [zero_add, ← aD, ← Algebra.smul_def] at this
          exact this }
    Fil_anti := fun a x hx => F_anti a hx
    one_mem := by
      have := F_o 1
      rw [map_one] at this
      exact this
    Fil_mul := F_mul
    Fil_exh := F_exh
    Fil_sep := F_sep
    Fil_G := fun g a x hx => F_G g a x hx
    χ := ((Units.map (PadicInt.Coe.ringHom (p := l)).toMonoidHom).comp χ).comp (GK K).subtype
    t := t
    t_unit := t_unit
    t_act := fun g => by
      rw [Algebra.smul_def]
      exact t_act g
    t_φ := by
      rw [Algebra.smul_def, map_natCast]
      exact t_φ
    mem_filtration_one := t1
    not_mem_filtration_two := t2
    fund := fund }, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl,
    fun _ _ => Iff.rfl, fun x c h => ?_⟩
  have : inc K x = c := Subtype.ext h.symm
  rw [← this]
  rfl
end GlobalTheory.MemLoc.PdEx
