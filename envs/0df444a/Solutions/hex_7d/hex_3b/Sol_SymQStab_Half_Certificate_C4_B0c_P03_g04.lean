-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:11:40.100206+00:00
-- url     : https://prove2.me/submissions/d98f03eb-fa73-4a81-9354-c7c86e752400

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0c_sub_65_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11359742 11359742) (.lf 12516362 12824897)) (.spT (.lf 11339254 11339254) (.lf 12498036 12806571))) (.lf 17703189 18147033)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_65_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11318869 11318869) (.lf 12479681 12787112)) (.spT (.lf 11298587 11298587) (.lf 12461400 12768831))) (.lf 17659926 18096242)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_65_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23189386 23189386) (.lf 25465614 26167128)) (.spT (.lf 23160435 23160435) (.lf 25453185 26142271))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_65_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11278407 11278407) (.lf 12438678 12745522)) (.spT (.lf 11258329 11258329) (.lf 12420448 12727292))) (.lf 17610502 18051947)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_65_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11238352 11238352) (.lf 12398125 12702885)) (.spT (.lf 11218474 11218474) (.lf 12386053 12690813))) (.spC (.lf 17576173 18068768) (.lf 17576173 18068768))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_65_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23131869 23131869) (.lf 25418230 26109404)) (.spT (.lf 23103682 23103682) (.lf 25393408 26084582))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_65_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11198696 11198696) (.lf 12367862 12673248)) (.spT (.lf 11179016 11179016) (.lf 12343777 12649162))) (.spC (.lf 17591715 18026032) (.lf 17557356 18008852))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_65_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11159434 11159434) (.lf 12325669 12631226)) (.spT (.lf 11139949 11139949) (.lf 12307649 12613206))) (.spC (.lf 17548788 17982962) (.lf 17531650 17974393))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_65_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23075870 23075870) (.lf 25368561 26059263)) (.spT (.lf 23048425 23048425) (.lf 25343811 26034513))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_65_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11120560 11120560) (.lf 12289632 12593165)) (.spT (.lf 11101266 11101266) (.lf 12277642 12575181))) (.spC (.lf 17514550 17946450) (.spT (.lf 16396093 16396093) (.lf 17497446 17937898)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_65_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11082068 11082068) (.lf 13730778 13730778)) (.spT (.lf 11062964 11062964) (.lf 13712970 13712970))) (.spC (.lf 17471728 17903485) (.spT (.lf 16362975 16362975) (.lf 17463196 17912016)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_65_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23021342 23021342) (.lf 25331376 26011865)) (.spT (.lf 22994616 22994616) (.lf 25306686 25987176))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_65 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11359742 11359742) (.lf 12516362 12824897)) (.spT (.lf 11339254 11339254) (.lf 12498036 12806571))) (.lf 17703189 18147033)) (.spT (.spC (.spT (.lf 11318869 11318869) (.lf 12479681 12787112)) (.spT (.lf 11298587 11298587) (.lf 12461400 12768831))) (.lf 17659926 18096242))) (.spC (.spT (.lf 23189386 23189386) (.lf 25465614 26167128)) (.spT (.lf 23160435 23160435) (.lf 25453185 26142271)))) (.spT (.spC (.spT (.spC (.spT (.lf 11278407 11278407) (.lf 12438678 12745522)) (.spT (.lf 11258329 11258329) (.lf 12420448 12727292))) (.lf 17610502 18051947)) (.spT (.spC (.spT (.lf 11238352 11238352) (.lf 12398125 12702885)) (.spT (.lf 11218474 11218474) (.lf 12386053 12690813))) (.spC (.lf 17576173 18068768) (.lf 17576173 18068768)))) (.spC (.spT (.lf 23131869 23131869) (.lf 25418230 26109404)) (.spT (.lf 23103682 23103682) (.lf 25393408 26084582))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11198696 11198696) (.lf 12367862 12673248)) (.spT (.lf 11179016 11179016) (.lf 12343777 12649162))) (.spC (.lf 17591715 18026032) (.lf 17557356 18008852))) (.spT (.spC (.spT (.lf 11159434 11159434) (.lf 12325669 12631226)) (.spT (.lf 11139949 11139949) (.lf 12307649 12613206))) (.spC (.lf 17548788 17982962) (.lf 17531650 17974393)))) (.spC (.spT (.lf 23075870 23075870) (.lf 25368561 26059263)) (.spT (.lf 23048425 23048425) (.lf 25343811 26034513)))) (.spT (.spC (.spT (.spC (.spT (.lf 11120560 11120560) (.lf 12289632 12593165)) (.spT (.lf 11101266 11101266) (.lf 12277642 12575181))) (.spC (.lf 17514550 17946450) (.spT (.lf 16396093 16396093) (.lf 17497446 17937898)))) (.spT (.spC (.spT (.lf 11082068 11082068) (.lf 13730778 13730778)) (.spT (.lf 11062964 11062964) (.lf 13712970 13712970))) (.spC (.lf 17471728 17903485) (.spT (.lf 16362975 16362975) (.lf 17463196 17912016))))) (.spC (.spT (.lf 23021342 23021342) (.lf 25331376 26011865)) (.spT (.lf 22994616 22994616) (.lf 25306686 25987176)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩) (by decide +kernel) c4_B0c_sub_65_p0 c4_B0c_sub_65_p1) c4_B0c_sub_65_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩) (by decide +kernel) c4_B0c_sub_65_p3 c4_B0c_sub_65_p4) c4_B0c_sub_65_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩) (by decide +kernel) c4_B0c_sub_65_p6 c4_B0c_sub_65_p7) c4_B0c_sub_65_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩) (by decide +kernel) c4_B0c_sub_65_p9 c4_B0c_sub_65_p10) c4_B0c_sub_65_p11)))

private theorem c4_B0c_sub_66_p0 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11043953 11043953) (.lf 13695253 13695253)) (.spT (.lf 11025035 11025035) (.lf 13677628 13677628))) (.spC (.lf 17430865 17860430) (.spT (.lf 16330221 16330221) (.lf 17430865 17877453)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_66_p1 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11006209 11006209) (.lf 13660094 13660094)) (.spT (.lf 10987475 10987475) (.lf 13642650 13642650))) (.spC (.spT (.lf 16313978 16313978) (.lf 17413876 17853093)) (.spT (.lf 16297824 16297824) (.lf 17396887 17844598)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_66_p2 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22968242 22968242) (.lf 25281892 25956675)) (.spT (.lf 22942214 22942214) (.lf 25257274 25932058))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_66_p3 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10968831 10968831) (.lf 13625295 13625295)) (.spT (.lf 10950278 10950278) (.lf 13608029 13608029))) (.spC (.spT (.lf 16281758 16281758) (.lf 17387442 17826173)) (.spT (.lf 16265780 16265780) (.lf 17370437 17809168)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_66_p4 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10931814 10931814) (.lf 13590852 13590852)) (.spT (.lf 10913439 10913439) (.lf 13573762 13573762))) (.spC (.spT (.lf 16249889 16249889) (.lf 17362166 17800752)) (.spT (.lf 16234084 16234084) (.lf 17345194 17783780)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_66_p5 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22916527 22916527) (.lf 25236938 25906829)) (.spT (.lf 22891176 22891176) (.lf 25212317 25882208))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_66_p6 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10895152 10895152) (.lf 13556759 13556759)) (.spT (.lf 10876953 10876953) (.lf 13539842 13539842))) (.spC (.spT (.lf 16218365 16218365) (.lf 17327381 17768263)) (.spT (.lf 16202731 16202731) (.lf 17310443 17751325)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_66_p7 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10858841 10858841) (.lf 13523011 13523011)) (.spT (.lf 10840815 10840815) (.lf 13506265 13506265))) (.spC (.spT (.lf 16187181 16187181) (.lf 17301933 17734164)) (.spT (.lf 16171716 16171716) (.lf 17285036 17717268)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_66_p8 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22866157 22866157) (.lf 25187845 25857357)) (.spT (.lf 22841464 22841464) (.lf 25163284 25832795))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_66_p9 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10822875 10822875) (.lf 13489604 13489604)) (.spT (.lf 10805020 10805020) (.lf 13473026 13473026))) (.spC (.spT (.lf 16156333 16156333) (.lf 17269390 17706367)) (.spT (.lf 16141033 16141033) (.lf 17252533 17689511)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_66_p10 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10787249 10787249) (.lf 13456532 13456532)) (.spT (.lf 10769563 10769563) (.lf 13440121 13440121))) (.spC (.spT (.lf 16125815 16125815) (.lf 17244138 17673841)) (.spT (.lf 16110679 16110679) (.lf 17227314 17657017)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_66_p11 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22817092 22817092) (.lf 25142788 25814490)) (.spT (.lf 22793038 22793038) (.lf 25130500 25789912))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_66 :
    evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11043953 11043953) (.lf 13695253 13695253)) (.spT (.lf 11025035 11025035) (.lf 13677628 13677628))) (.spC (.lf 17430865 17860430) (.spT (.lf 16330221 16330221) (.lf 17430865 17877453)))) (.spT (.spC (.spT (.lf 11006209 11006209) (.lf 13660094 13660094)) (.spT (.lf 10987475 10987475) (.lf 13642650 13642650))) (.spC (.spT (.lf 16313978 16313978) (.lf 17413876 17853093)) (.spT (.lf 16297824 16297824) (.lf 17396887 17844598))))) (.spC (.spT (.lf 22968242 22968242) (.lf 25281892 25956675)) (.spT (.lf 22942214 22942214) (.lf 25257274 25932058)))) (.spT (.spC (.spT (.spC (.spT (.lf 10968831 10968831) (.lf 13625295 13625295)) (.spT (.lf 10950278 10950278) (.lf 13608029 13608029))) (.spC (.spT (.lf 16281758 16281758) (.lf 17387442 17826173)) (.spT (.lf 16265780 16265780) (.lf 17370437 17809168)))) (.spT (.spC (.spT (.lf 10931814 10931814) (.lf 13590852 13590852)) (.spT (.lf 10913439 10913439) (.lf 13573762 13573762))) (.spC (.spT (.lf 16249889 16249889) (.lf 17362166 17800752)) (.spT (.lf 16234084 16234084) (.lf 17345194 17783780))))) (.spC (.spT (.lf 22916527 22916527) (.lf 25236938 25906829)) (.spT (.lf 22891176 22891176) (.lf 25212317 25882208))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10895152 10895152) (.lf 13556759 13556759)) (.spT (.lf 10876953 10876953) (.lf 13539842 13539842))) (.spC (.spT (.lf 16218365 16218365) (.lf 17327381 17768263)) (.spT (.lf 16202731 16202731) (.lf 17310443 17751325)))) (.spT (.spC (.spT (.lf 10858841 10858841) (.lf 13523011 13523011)) (.spT (.lf 10840815 10840815) (.lf 13506265 13506265))) (.spC (.spT (.lf 16187181 16187181) (.lf 17301933 17734164)) (.spT (.lf 16171716 16171716) (.lf 17285036 17717268))))) (.spC (.spT (.lf 22866157 22866157) (.lf 25187845 25857357)) (.spT (.lf 22841464 22841464) (.lf 25163284 25832795)))) (.spT (.spC (.spT (.spC (.spT (.lf 10822875 10822875) (.lf 13489604 13489604)) (.spT (.lf 10805020 10805020) (.lf 13473026 13473026))) (.spC (.spT (.lf 16156333 16156333) (.lf 17269390 17706367)) (.spT (.lf 16141033 16141033) (.lf 17252533 17689511)))) (.spT (.spC (.spT (.lf 10787249 10787249) (.lf 13456532 13456532)) (.spT (.lf 10769563 10769563) (.lf 13440121 13440121))) (.spC (.spT (.lf 16125815 16125815) (.lf 17244138 17673841)) (.spT (.lf 16110679 16110679) (.lf 17227314 17657017))))) (.spC (.spT (.lf 22817092 22817092) (.lf 25142788 25814490)) (.spT (.lf 22793038 22793038) (.lf 25130500 25789912)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩) (by decide +kernel) c4_B0c_sub_66_p0 c4_B0c_sub_66_p1) c4_B0c_sub_66_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩) (by decide +kernel) c4_B0c_sub_66_p3 c4_B0c_sub_66_p4) c4_B0c_sub_66_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩) (by decide +kernel) c4_B0c_sub_66_p6 c4_B0c_sub_66_p7) c4_B0c_sub_66_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩) (by decide +kernel) c4_B0c_sub_66_p9 c4_B0c_sub_66_p10) c4_B0c_sub_66_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11359742 11359742) (.lf 12516362 12824897)) (.spT (.lf 11339254 11339254) (.lf 12498036 12806571))) (.lf 17703189 18147033)) (.spT (.spC (.spT (.lf 11318869 11318869) (.lf 12479681 12787112)) (.spT (.lf 11298587 11298587) (.lf 12461400 12768831))) (.lf 17659926 18096242))) (.spC (.spT (.lf 23189386 23189386) (.lf 25465614 26167128)) (.spT (.lf 23160435 23160435) (.lf 25453185 26142271)))) (.spT (.spC (.spT (.spC (.spT (.lf 11278407 11278407) (.lf 12438678 12745522)) (.spT (.lf 11258329 11258329) (.lf 12420448 12727292))) (.lf 17610502 18051947)) (.spT (.spC (.spT (.lf 11238352 11238352) (.lf 12398125 12702885)) (.spT (.lf 11218474 11218474) (.lf 12386053 12690813))) (.spC (.lf 17576173 18068768) (.lf 17576173 18068768)))) (.spC (.spT (.lf 23131869 23131869) (.lf 25418230 26109404)) (.spT (.lf 23103682 23103682) (.lf 25393408 26084582))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11198696 11198696) (.lf 12367862 12673248)) (.spT (.lf 11179016 11179016) (.lf 12343777 12649162))) (.spC (.lf 17591715 18026032) (.lf 17557356 18008852))) (.spT (.spC (.spT (.lf 11159434 11159434) (.lf 12325669 12631226)) (.spT (.lf 11139949 11139949) (.lf 12307649 12613206))) (.spC (.lf 17548788 17982962) (.lf 17531650 17974393)))) (.spC (.spT (.lf 23075870 23075870) (.lf 25368561 26059263)) (.spT (.lf 23048425 23048425) (.lf 25343811 26034513)))) (.spT (.spC (.spT (.spC (.spT (.lf 11120560 11120560) (.lf 12289632 12593165)) (.spT (.lf 11101266 11101266) (.lf 12277642 12575181))) (.spC (.lf 17514550 17946450) (.spT (.lf 16396093 16396093) (.lf 17497446 17937898)))) (.spT (.spC (.spT (.lf 11082068 11082068) (.lf 13730778 13730778)) (.spT (.lf 11062964 11062964) (.lf 13712970 13712970))) (.spC (.lf 17471728 17903485) (.spT (.lf 16362975 16362975) (.lf 17463196 17912016))))) (.spC (.spT (.lf 23021342 23021342) (.lf 25331376 26011865)) (.spT (.lf 22994616 22994616) (.lf 25306686 25987176)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11043953 11043953) (.lf 13695253 13695253)) (.spT (.lf 11025035 11025035) (.lf 13677628 13677628))) (.spC (.lf 17430865 17860430) (.spT (.lf 16330221 16330221) (.lf 17430865 17877453)))) (.spT (.spC (.spT (.lf 11006209 11006209) (.lf 13660094 13660094)) (.spT (.lf 10987475 10987475) (.lf 13642650 13642650))) (.spC (.spT (.lf 16313978 16313978) (.lf 17413876 17853093)) (.spT (.lf 16297824 16297824) (.lf 17396887 17844598))))) (.spC (.spT (.lf 22968242 22968242) (.lf 25281892 25956675)) (.spT (.lf 22942214 22942214) (.lf 25257274 25932058)))) (.spT (.spC (.spT (.spC (.spT (.lf 10968831 10968831) (.lf 13625295 13625295)) (.spT (.lf 10950278 10950278) (.lf 13608029 13608029))) (.spC (.spT (.lf 16281758 16281758) (.lf 17387442 17826173)) (.spT (.lf 16265780 16265780) (.lf 17370437 17809168)))) (.spT (.spC (.spT (.lf 10931814 10931814) (.lf 13590852 13590852)) (.spT (.lf 10913439 10913439) (.lf 13573762 13573762))) (.spC (.spT (.lf 16249889 16249889) (.lf 17362166 17800752)) (.spT (.lf 16234084 16234084) (.lf 17345194 17783780))))) (.spC (.spT (.lf 22916527 22916527) (.lf 25236938 25906829)) (.spT (.lf 22891176 22891176) (.lf 25212317 25882208))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10895152 10895152) (.lf 13556759 13556759)) (.spT (.lf 10876953 10876953) (.lf 13539842 13539842))) (.spC (.spT (.lf 16218365 16218365) (.lf 17327381 17768263)) (.spT (.lf 16202731 16202731) (.lf 17310443 17751325)))) (.spT (.spC (.spT (.lf 10858841 10858841) (.lf 13523011 13523011)) (.spT (.lf 10840815 10840815) (.lf 13506265 13506265))) (.spC (.spT (.lf 16187181 16187181) (.lf 17301933 17734164)) (.spT (.lf 16171716 16171716) (.lf 17285036 17717268))))) (.spC (.spT (.lf 22866157 22866157) (.lf 25187845 25857357)) (.spT (.lf 22841464 22841464) (.lf 25163284 25832795)))) (.spT (.spC (.spT (.spC (.spT (.lf 10822875 10822875) (.lf 13489604 13489604)) (.spT (.lf 10805020 10805020) (.lf 13473026 13473026))) (.spC (.spT (.lf 16156333 16156333) (.lf 17269390 17706367)) (.spT (.lf 16141033 16141033) (.lf 17252533 17689511)))) (.spT (.spC (.spT (.lf 10787249 10787249) (.lf 13456532 13456532)) (.spT (.lf 10769563 10769563) (.lf 13440121 13440121))) (.spC (.spT (.lf 16125815 16125815) (.lf 17244138 17673841)) (.spT (.lf 16110679 16110679) (.lf 17227314 17657017))))) (.spC (.spT (.lf 22817092 22817092) (.lf 25142788 25814490)) (.spT (.lf 22793038 22793038) (.lf 25130500 25789912)))))) = true) :=
  ⟨c4_B0c_sub_65, c4_B0c_sub_66⟩
