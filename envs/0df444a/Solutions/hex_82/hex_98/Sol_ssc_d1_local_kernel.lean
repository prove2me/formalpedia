-- Prove2me | solution 1 for ssc_d1_local_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:16.581227+00:00
-- url     : https://prove2.me/submissions/0a25e5f8-fbfe-423d-a24e-0754b03cc449

import Definitions.hex_b1.hex_0d.Def_SscRecursion
import Theorems.hex_54.hex_5d.Thm_ssc_d1_packed_row_split


theorem solution {R K : Type} [CommRing R] [Fintype K] [DecidableEq K] {n a r : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (inj : Function.Injective L.place) (hom : Ssc.D1.dyadicIntegers →+* R)
    (t : Ssc.D1.Grid a) (nz : t≠0) (level : Ssc.D1.gridLevel t=L.coord.val) (p : ℕ) (z : R) (prec : (2:R)^p=0) :
    let W := Ssc.D1.portWeight hom L.place t z
    L.RowExpansion p W (L.kernelTable p W) := by
  classical
  let W := Ssc.D1.portWeight hom L.place t z
  have higher : (2:R)^(p+1)=0 := by simp [pow_succ,prec]
  choose Q support rows using (fun e =>
    ssc_d1_packed_row_split hom L.place inj L.symbols t nz L.coord level p z higher e)
  have existsTable : ∃ Q, L.RowExpansion p W Q := ⟨Q,support,rows⟩
  change L.RowExpansion p W (L.kernelTable p W)
  rw [Ssc.D1.TileLayout.kernelTable,dif_pos existsTable]
  exact existsTable.choose_spec
