-- Prove2me | solution 1 for GlobalTheory.VolOnto.exists_unit_cols
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:01:50.12542+00:00
-- url     : https://prove2.me/submissions/fe7d29b7-6d8b-4f5e-aff2-7046993240bf

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixHomLatticeLeSpanIdealHomImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolOnto
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
theorem solution {W : Type} [CommRing W] [IsLocalRing W] {k : ℕ} (G : Set (Fin k → W))
    (hG : Submodule.span W G = ⊤) :
    ∃ T : Matrix (Fin k) (Fin k) W, IsUnit T.det ∧ ∀ j, (fun i => T i j) ∈ G := by
  classical
  let r := IsLocalRing.residue W
  let red : (Fin k → W) → (Fin k → IsLocalRing.ResidueField W) := fun c i => r (c i)
  have hred : ∀ c ∈ Submodule.span W G,
      red c ∈ Submodule.span (IsLocalRing.ResidueField W) (red '' G) := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero =>
      have : red 0 = 0 := by ext i; simp [red]
      rw [this]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have : red (x + y) = red x + red y := by ext i; simp [red]
      rw [this]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : red (a • x) = r a • red x := by
        ext i
        simp only [red, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [this]; exact Submodule.smul_mem _ _ hx
  have htop : Submodule.span (IsLocalRing.ResidueField W) (red '' G) = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    choose c hc using fun i => IsLocalRing.residue_surjective (v i)
    have : red c = v := funext hc
    rw [← this]
    exact hred c (hG ▸ Submodule.mem_top)
  obtain ⟨b, hbG, hbs, hbli⟩ := exists_linearIndependent (IsLocalRing.ResidueField W) (red '' G)
  let bs := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbs, htop])
  haveI : Fintype b := Module.Basis.fintypeIndexOfRankLtAleph0 bs (by simp)
  have hcard : Fintype.card (Fin k) = Fintype.card b := by
    have := Module.finrank_eq_card_basis bs
    simpa using this
  let e : Fin k ≃ b := Fintype.equivOfCardEq hcard
  have hex : ∀ j : Fin k, ∃ c ∈ G, red c = ((e j : b) : Fin k → IsLocalRing.ResidueField W) := by
    intro j
    obtain ⟨c, hc, h⟩ := hbG (e j).2
    exact ⟨c, hc, h⟩
  choose c hcG hcr using hex
  refine ⟨Matrix.of fun i j => c j i, ?_, fun j => hcG j⟩
  let bs' := bs.reindex e.symm
  have hT : (Matrix.of fun i j => c j i : Matrix (Fin k) (Fin k) W).map r =
      (Pi.basisFun (IsLocalRing.ResidueField W) (Fin k)).toMatrix bs' := by
    ext i j
    have := congrFun (hcr j) i
    simpa [Module.Basis.toMatrix_apply, bs', bs, red] using this
  have hU : IsUnit ((Pi.basisFun (IsLocalRing.ResidueField W) (Fin k)).toMatrix bs').det :=
    Matrix.isUnit_det_of_right_inverse (Module.Basis.toMatrix_mul_toMatrix_flip _ _)
  rw [← hT] at hU
  have h2 : r (Matrix.of fun i j => c j i : Matrix (Fin k) (Fin k) W).det =
      ((Matrix.of fun i j => c j i : Matrix (Fin k) (Fin k) W).map r).det := RingHom.map_det r _
  rw [← h2] at hU
  exact isUnit_of_map_unit r _ hU
