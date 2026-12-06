-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.at_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:26:00.932216+00:00
-- url     : https://prove2.me/submissions/900df921-a5ee-4ab7-80d4-1f28ae9fe8f0

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_1b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpaceStatement
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegralStatement
import Definitions.hex_cd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeModStatement
import Definitions.hex_89.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupMatrixIsomorphismStatement
import Definitions.hex_4f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverseStatement
import Definitions.hex_e1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProductStatement
import Definitions.hex_59.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeoLevelActionIffGeoAct
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_GeoActCompare_conclusion_iff
import Theorems.hex_81.hex_7a.Thm_GlobalTheory_GeoActCompare_exists_chiProd_eq
import Theorems.hex_67.hex_aa.Thm_GlobalTheory_GeoActCompare_half_eq_prod
import Theorems.hex_97.hex_7e.Thm_GlobalTheory_GeoActCompare_isInvTame_iff
import Theorems.hex_62.hex_97.Thm_GlobalTheory_T_exists_lattice_basis_hermitian_space
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
  Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory.FormTies (levFull)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Half
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
end Half
end GlobalTheory.GeoActCompare
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
  Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory.FormTies (levFull)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution {T : CoreJ D} (hT : LawsJ T) {j : ℕ} (hj : InR D j) :
    (∀ (hr : (D.sp.W j).rank = D.R.r) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)),
      (∀ w, w ∈ Pg ↔ T.Q.l.Mb ≤ w.asIdeal) →
      ∀ β : GL (Fin D.R.r) (EAf D), LatticeBasisLifts.IsLatBasis (D.sp.W j) hr β →
      ∀ χ : ∀ w : ↥Pg, (Formalism.L2.DIV.kP w.1)ˣ →* (T.Q.c.F)ˣ,
        LatticeBasisLifts.IsInvTame T.toCore.σ₀ Pg (T.chiW j T.toCore.σ₀) χ →
        (∀ g, ∃ γ₀, LatticeBasisLifts.Induces (T.Q.Dw j) T.Q.l (D.sp.W j) hr (T.iota j) β Pg g γ₀) ∧
        ∀ γ : Formalism.L2.DIV.G0 Pg D.R.r → (T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La,
          (∀ g, LatticeBasisLifts.Induces (T.Q.Dw j) T.Q.l (D.sp.W j) hr (T.iota j) β Pg g (γ g)) →
            LatticeBasisLifts.LevelActionLaws T j β Pg χ γ) ↔
    ∀ χ : (𝓞 D.host.E ⧸ T.Q.l.Mb)ˣ →* (T.Q.c.F)ˣ,
      LevelLiftConditions.IsInvTame T.σ₀ T.Q.l.Mb (T.Q.l.Mb.map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E)) (T.chiW j T.σ₀) χ →
        LevelLiftConditions.GeoActAt T j χ := by
  constructor
  · intro H χ' hχ'
    have hr : (D.sp.W j).rank = D.R.r := D.sp.W_rank j hj.1 hj.2
    obtain ⟨β, hβ⟩ := GlobalTheory.T.exists_lattice_basis_hermitian_space D (D.sp.W j) _ hr
    let Pg := (Ideal.finite_factors (I := T.Q.l.Mb) (half_ne_bot T.Q.l)).toFinset
    have hPg : ∀ w, w ∈ Pg ↔ T.Q.l.Mb ≤ w.asIdeal := fun w => by
      rw [Set.Finite.mem_toFinset]
      exact Ideal.dvd_iff_le
    obtain ⟨χ, rfl⟩ := exists_chiProd_eq (half_eq_prod hT hPg) (fun w => (hPg w.1).1 w.2) χ'
    exact (conclusion_iff hT hj hr hPg β hβ χ).1 (H hr Pg hPg β hβ χ ((isInvTame_iff hT hj _ χ).2 hχ'))
  · intro H hr Pg hPg β hβ χ hχ
    exact (conclusion_iff hT hj hr hPg β hβ χ).2 (H _ ((isInvTame_iff hT hj _ χ).1 hχ))
