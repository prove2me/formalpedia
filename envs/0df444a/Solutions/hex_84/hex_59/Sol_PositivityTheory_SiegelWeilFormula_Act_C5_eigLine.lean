-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C5.eigLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:47:18.434894+00:00
-- url     : https://prove2.me/submissions/0e6c61cf-6628-454f-b39d-68c9bf35f2c7

import Definitions.hex_3e.hex_43.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_EllA
import Definitions.hex_80.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ProjectedBlockUpperSum
import Theorems.hex_3b.hex_ae.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_sigNeId
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e2.hex_84.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}
variable {R : RD d} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
namespace PositivityTheory.SiegelWeilFormula.Act.C5
theorem _root_.solution (hcm : IsCMExt F E σ) (ε : ℤˣ) {δ : E} (hδ0 : δ ≠ 0) (hδ : σ δ = -(((ε : ℤ) : E)) * δ) {e : E}
    (he : σ e = -(((ε : ℤ) : E)) * e) : ∃ c : F, c • δ = e := by
  have h2 : Module.finrank F E = 2 := hcm.2.2.1
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  set V : Submodule F E := LinearMap.ker (σ.toLinearMap + ((ε : ℤ) : F) • LinearMap.id) with hV
  have hmem : ∀ x, x ∈ V ↔ σ x + ((ε : ℤ) : E) * x = 0 := by
    intro x
    rw [hV, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      Algebra.smul_def, map_intCast]
  have hδV : δ ∈ V := by rw [hmem, hδ]; ring
  have heV : e ∈ V := by rw [hmem, he]; ring
  have hne : V ≠ ⊤ := by
    intro htop
    have h1 : (1 : E) ∈ V := htop ▸ Submodule.mem_top
    rw [hmem, map_one, mul_one] at h1
    obtain ⟨x, hx⟩ := sigNeId hcm
    have hx' : x ∈ V := htop ▸ Submodule.mem_top
    rw [hmem] at hx'
    apply hx
    have : ((ε : ℤ) : E) = -1 := by linear_combination h1
    rw [this] at hx'
    linear_combination hx'
  have hlt := Submodule.finrank_lt hne
  have hpos : 0 < Module.finrank F V := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨δ, hδV⟩, fun h => hδ0 (congrArg Subtype.val h)⟩
  have h1 : Module.finrank F V = 1 := by omega
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨δ, hδV⟩ : V) (fun h => hδ0 (congrArg Subtype.val h))).1 h1 ⟨e, heV⟩
  exact ⟨c, congrArg Subtype.val hc⟩
end PositivityTheory.SiegelWeilFormula.Act.C5
