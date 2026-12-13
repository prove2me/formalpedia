-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:26:20.172308+00:00
-- url     : https://prove2.me/submissions/c19b7152-8741-496f-9f10-17752f964d24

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_83_p0 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15599479 17774421) (.lf 18152121 20752504)) (.spT (.lf 15498213 17727012) (.lf 18116633 20699272))) (.lf 28578733 32660339)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p1 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15558965 17704559) (.lf 18104977 20674907)) (.spT (.lf 15465620 17664825) (.lf 18078533 20630834))) (.lf 28628062 32674375)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p2 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15450539 17634620) (.lf 18060904 20597737)) (.spT (.lf 15435480 17531820) (.lf 18043301 20562530))) (.lf 28586208 32597266)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p3 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15412892 17500270) (.lf 18016896 20526546)) (.spT (.lf 15390325 17460736) (.lf 17990517 20482581))) (.lf 28558305 32523155)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p4 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15305133 17433425) (.lf 17973000 20452328)) (.spT (.lf 15282702 17402729) (.lf 17946659 20417207))) (.lf 28516560 32457741)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p5 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15275262 17298294) (.lf 17937922 20381375)) (.spT (.lf 15252853 17276502) (.lf 17911607 20355060))) (.lf 28488739 32383847)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p6 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15242654 17245009) (.lf 17899630 20321508)) (.spT (.lf 15227812 17213147) (.lf 17882201 20286650))) (.lf 28537630 32409038)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p7 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15205546 17181420) (.lf 17856054 20250430)) (.spT (.lf 15190711 17149574) (.lf 17838633 20215589))) (.lf 28433151 32349481)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p8 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15175879 17191927) (.lf 17821216 20185335)) (.spT (.lf 15153660 17161520) (.lf 17795124 20150545))) (.lf 28481946 32284069)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p9 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15069424 17061817) (.lf 17777754 20117369)) (.spT (.lf 15054694 17038737) (.lf 17760376 20091301))) (.lf 28454145 32221672)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p10 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15039999 17011187) (.lf 17743040 20060772)) (.spT (.lf 15094524 16979448) (.lf 17725679 20026049))) (.lf 28426372 32170621)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p11 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15084082 16952381) (.lf 17713417 19996875)) (.spT (.lf 15069380 16929452) (.lf 17696152 19970978))) (.lf 28502697 32156395)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p12 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14985638 16901986) (.lf 17678909 19940548)) (.spT (.lf 14971017 16870455) (.lf 17661661 19906053))) (.lf 28474923 32105468)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p13 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14956404 16848943) (.lf 17644422 19881578)) (.spT (.lf 14941799 16826058) (.lf 17627191 19855732))) (.lf 28447129 32088250)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p14 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14925524 16793966) (.lf 17607991 19820340)) (.spT (.lf 14918243 16769675) (.lf 17599402 19794572))) (.lf 28478221 32040249)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_83_p15 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14840414 16686554) (.lf 17588639 19778306)) (.spT (.lf 14825964 16655312) (.lf 17571513 19744054))) (.lf 28464323 31992295)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_83 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15599479 17774421) (.lf 18152121 20752504)) (.spT (.lf 15498213 17727012) (.lf 18116633 20699272))) (.lf 28578733 32660339)) (.spT (.spC (.spT (.lf 15558965 17704559) (.lf 18104977 20674907)) (.spT (.lf 15465620 17664825) (.lf 18078533 20630834))) (.lf 28628062 32674375))) (.spC (.spT (.spC (.spT (.lf 15450539 17634620) (.lf 18060904 20597737)) (.spT (.lf 15435480 17531820) (.lf 18043301 20562530))) (.lf 28586208 32597266)) (.spT (.spC (.spT (.lf 15412892 17500270) (.lf 18016896 20526546)) (.spT (.lf 15390325 17460736) (.lf 17990517 20482581))) (.lf 28558305 32523155)))) (.spC (.spC (.spT (.spC (.spT (.lf 15305133 17433425) (.lf 17973000 20452328)) (.spT (.lf 15282702 17402729) (.lf 17946659 20417207))) (.lf 28516560 32457741)) (.spT (.spC (.spT (.lf 15275262 17298294) (.lf 17937922 20381375)) (.spT (.lf 15252853 17276502) (.lf 17911607 20355060))) (.lf 28488739 32383847))) (.spC (.spT (.spC (.spT (.lf 15242654 17245009) (.lf 17899630 20321508)) (.spT (.lf 15227812 17213147) (.lf 17882201 20286650))) (.lf 28537630 32409038)) (.spT (.spC (.spT (.lf 15205546 17181420) (.lf 17856054 20250430)) (.spT (.lf 15190711 17149574) (.lf 17838633 20215589))) (.lf 28433151 32349481))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15175879 17191927) (.lf 17821216 20185335)) (.spT (.lf 15153660 17161520) (.lf 17795124 20150545))) (.lf 28481946 32284069)) (.spT (.spC (.spT (.lf 15069424 17061817) (.lf 17777754 20117369)) (.spT (.lf 15054694 17038737) (.lf 17760376 20091301))) (.lf 28454145 32221672))) (.spC (.spT (.spC (.spT (.lf 15039999 17011187) (.lf 17743040 20060772)) (.spT (.lf 15094524 16979448) (.lf 17725679 20026049))) (.lf 28426372 32170621)) (.spT (.spC (.spT (.lf 15084082 16952381) (.lf 17713417 19996875)) (.spT (.lf 15069380 16929452) (.lf 17696152 19970978))) (.lf 28502697 32156395)))) (.spC (.spC (.spT (.spC (.spT (.lf 14985638 16901986) (.lf 17678909 19940548)) (.spT (.lf 14971017 16870455) (.lf 17661661 19906053))) (.lf 28474923 32105468)) (.spT (.spC (.spT (.lf 14956404 16848943) (.lf 17644422 19881578)) (.spT (.lf 14941799 16826058) (.lf 17627191 19855732))) (.lf 28447129 32088250))) (.spC (.spT (.spC (.spT (.lf 14925524 16793966) (.lf 17607991 19820340)) (.spT (.lf 14918243 16769675) (.lf 17599402 19794572))) (.lf 28478221 32040249)) (.spT (.spC (.spT (.lf 14840414 16686554) (.lf 17588639 19778306)) (.spT (.lf 14825964 16655312) (.lf 17571513 19744054))) (.lf 28464323 31992295)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B4_sub_83_p0 c4_B4_sub_83_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B4_sub_83_p2 c4_B4_sub_83_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B4_sub_83_p4 c4_B4_sub_83_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B4_sub_83_p6 c4_B4_sub_83_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B4_sub_83_p8 c4_B4_sub_83_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B4_sub_83_p10 c4_B4_sub_83_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B4_sub_83_p12 c4_B4_sub_83_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B4_sub_83_p14 c4_B4_sub_83_p15))))

private theorem c4_B4_sub_84_p0 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43752189 43752189) (.lf 44277786 51698450)) (.spT (.lf 43722284 43722284) (.lf 44277786 51655210))) (.spT (.lf 43678854 43678854) (.lf 44256166 51590350))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_84_p1 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 43623560 43623560) (.lf 44256187 51525596)) (.spT (.lf 43571179 43571179) (.lf 44234588 51439200))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_84_p2 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43521638 43521638) (.lf 44234578 51374340)) (.spT (.lf 43474863 43474863) (.lf 44212989 51287987))) (.spC (.spT (.lf 43430786 43430786) (.lf 44212989 51223221)) (.spT (.lf 43389340 43389340) (.lf 44212989 51158456)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_84_p3 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43350461 43350461) (.lf 44212989 51093607)) (.spT (.lf 43314089 43314089) (.lf 44212989 51028842))) (.spC (.spT (.lf 43280163 43280163) (.lf 44212989 50985602)) (.spT (.lf 43248627 43248627) (.lf 44234578 50920837)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_84_p4 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43219427 43219427) (.lf 44234578 50877649)) (.spT (.lf 43192511 43192511) (.lf 44256177 50834451))) (.spC (.spT (.lf 43167827 43167827) (.lf 44256177 50791232)) (.spT (.lf 43145326 43145326) (.lf 44277797 50747992)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_84_p5 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43124963 43124963) (.lf 44299005 50705079)) (.spT (.lf 43106692 43106692) (.lf 44299005 50661818))) (.spC (.spT (.lf 43090469 43090469) (.lf 44320636 50618525)) (.spT (.lf 43076253 43076253) (.lf 44342287 50596874)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_84_p6 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43064003 43064003) (.lf 44385612 50575233)) (.spT (.lf 43053681 43053681) (.lf 44407284 50531888))) (.spC (.spT (.lf 43045248 43045248) (.lf 44428957 50510194)) (.spT (.lf 43038669 43038669) (.lf 44450661 50488489)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_84_p7 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43033909 43033909) (.lf 44493785 50466742)) (.spT (.lf 43030934 43030934) (.lf 44515521 50445006))) (.spC (.spT (.lf 43029711 43029711) (.lf 44558993 50423249)) (.spT (.lf 43030211 43030211) (.lf 44602529 50423249)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_84_p8 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43032401 43032401) (.lf 44624393 50401438)) (.spT (.lf 43036253 43036253) (.lf 44667992 50401438))) (.spC (.spT (.lf 43041740 43041740) (.lf 44711592 50379628)) (.spT (.lf 43048833 43048833) (.lf 44755277 50379628)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_84 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43752189 43752189) (.lf 44277786 51698450)) (.spT (.lf 43722284 43722284) (.lf 44277786 51655210))) (.spT (.lf 43678854 43678854) (.lf 44256166 51590350))) (.spC (.spT (.lf 43623560 43623560) (.lf 44256187 51525596)) (.spT (.lf 43571179 43571179) (.lf 44234588 51439200)))) (.spC (.spC (.spT (.lf 43521638 43521638) (.lf 44234578 51374340)) (.spT (.lf 43474863 43474863) (.lf 44212989 51287987))) (.spC (.spT (.lf 43430786 43430786) (.lf 44212989 51223221)) (.spT (.lf 43389340 43389340) (.lf 44212989 51158456))))) (.spC (.spC (.spC (.spT (.lf 43350461 43350461) (.lf 44212989 51093607)) (.spT (.lf 43314089 43314089) (.lf 44212989 51028842))) (.spC (.spT (.lf 43280163 43280163) (.lf 44212989 50985602)) (.spT (.lf 43248627 43248627) (.lf 44234578 50920837)))) (.spC (.spC (.spT (.lf 43219427 43219427) (.lf 44234578 50877649)) (.spT (.lf 43192511 43192511) (.lf 44256177 50834451))) (.spC (.spT (.lf 43167827 43167827) (.lf 44256177 50791232)) (.spT (.lf 43145326 43145326) (.lf 44277797 50747992)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43124963 43124963) (.lf 44299005 50705079)) (.spT (.lf 43106692 43106692) (.lf 44299005 50661818))) (.spC (.spT (.lf 43090469 43090469) (.lf 44320636 50618525)) (.spT (.lf 43076253 43076253) (.lf 44342287 50596874)))) (.spC (.spC (.spT (.lf 43064003 43064003) (.lf 44385612 50575233)) (.spT (.lf 43053681 43053681) (.lf 44407284 50531888))) (.spC (.spT (.lf 43045248 43045248) (.lf 44428957 50510194)) (.spT (.lf 43038669 43038669) (.lf 44450661 50488489))))) (.spC (.spC (.spC (.spT (.lf 43033909 43033909) (.lf 44493785 50466742)) (.spT (.lf 43030934 43030934) (.lf 44515521 50445006))) (.spC (.spT (.lf 43029711 43029711) (.lf 44558993 50423249)) (.spT (.lf 43030211 43030211) (.lf 44602529 50423249)))) (.spC (.spC (.spT (.lf 43032401 43032401) (.lf 44624393 50401438)) (.spT (.lf 43036253 43036253) (.lf 44667992 50401438))) (.spC (.spT (.lf 43041740 43041740) (.lf 44711592 50379628)) (.spT (.lf 43048833 43048833) (.lf 44755277 50379628))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B4_sub_84_p0 c4_B4_sub_84_p1) c4_B4_sub_84_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B4_sub_84_p3 c4_B4_sub_84_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B4_sub_84_p5 c4_B4_sub_84_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B4_sub_84_p7 c4_B4_sub_84_p8)))

private theorem c4_B4_sub_85_p0 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64283583 75149523) (.lf 74464241 87075437)) (.spT (.lf 64377795 75022913) (.lf 74573373 86966305))) (.spC (.spT (.lf 64472221 74932481) (.lf 74682754 86893391)) (.spT (.lf 64598267 74836093) (.lf 74828761 86820387)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_85_p1 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64693141 74745041) (.lf 74938661 86746936)) (.spT (.lf 64819680 74684920) (.lf 75085241 86710291))) (.spC (.spT (.lf 64977854 74655522) (.lf 75268465 86710237)) (.spT (.lf 65136724 74773417) (.lf 75452495 86710237)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_85_p2 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65144829 74742556) (.lf 75632999 86707932)) (.spT (.lf 65452112 74713315) (.lf 75817831 86707932))) (.spC (.spT (.lf 65495819 74715090) (.lf 76040498 86744935)) (.spT (.lf 65687983 74754162) (.lf 76263599 86819302)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_85_p3 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65731062 74755960) (.lf 76487054 86856451)) (.spT (.lf 65923821 74795242) (.lf 76711356 86931219))) (.spC (.spT (.lf 66117463 74834582) (.lf 76936684 87006206)) (.spT (.lf 66343893 74905819) (.lf 77200166 87119127)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_85 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 64283583 75149523) (.lf 74464241 87075437)) (.spT (.lf 64377795 75022913) (.lf 74573373 86966305))) (.spC (.spT (.lf 64472221 74932481) (.lf 74682754 86893391)) (.spT (.lf 64598267 74836093) (.lf 74828761 86820387)))) (.spC (.spC (.spT (.lf 64693141 74745041) (.lf 74938661 86746936)) (.spT (.lf 64819680 74684920) (.lf 75085241 86710291))) (.spC (.spT (.lf 64977854 74655522) (.lf 75268465 86710237)) (.spT (.lf 65136724 74773417) (.lf 75452495 86710237))))) (.spC (.spC (.spC (.spT (.lf 65144829 74742556) (.lf 75632999 86707932)) (.spT (.lf 65452112 74713315) (.lf 75817831 86707932))) (.spC (.spT (.lf 65495819 74715090) (.lf 76040498 86744935)) (.spT (.lf 65687983 74754162) (.lf 76263599 86819302)))) (.spC (.spC (.spT (.lf 65731062 74755960) (.lf 76487054 86856451)) (.spT (.lf 65923821 74795242) (.lf 76711356 86931219))) (.spC (.spT (.lf 66117463 74834582) (.lf 76936684 87006206)) (.spT (.lf 66343893 74905819) (.lf 77200166 87119127)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B4_sub_85_p0 c4_B4_sub_85_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B4_sub_85_p2 c4_B4_sub_85_p3))

private theorem c4_B4_sub_86_p0 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 114721691 133825769) (.lf 134719050 158033098)) (.spT (.lf 115396194 134808129) (.lf 135511127 158099104))) (.spC (.spT (.lf 116129553 134325815) (.lf 136372319 158297512)) (.spT (.lf 116925740 134428600) (.lf 137307291 158564647)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_86_p1 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 117126092 134606827) (.lf 138176404 158895648)) (.spT (.lf 118044728 134890461) (.lf 139260140 159369782))) (.spC (.spT (.lf 118971506 135724898) (.lf 140353481 159848152)) (.spT (.lf 119962935 136143077) (.lf 141523094 160467359)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_86 :
    evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 114721691 133825769) (.lf 134719050 158033098)) (.spT (.lf 115396194 134808129) (.lf 135511127 158099104))) (.spC (.spT (.lf 116129553 134325815) (.lf 136372319 158297512)) (.spT (.lf 116925740 134428600) (.lf 137307291 158564647)))) (.spC (.spC (.spT (.lf 117126092 134606827) (.lf 138176404 158895648)) (.spT (.lf 118044728 134890461) (.lf 139260140 159369782))) (.spC (.spT (.lf 118971506 135724898) (.lf 140353481 159848152)) (.spT (.lf 119962935 136143077) (.lf 141523094 160467359))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B4_sub_86_p0 c4_B4_sub_86_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15599479 17774421) (.lf 18152121 20752504)) (.spT (.lf 15498213 17727012) (.lf 18116633 20699272))) (.lf 28578733 32660339)) (.spT (.spC (.spT (.lf 15558965 17704559) (.lf 18104977 20674907)) (.spT (.lf 15465620 17664825) (.lf 18078533 20630834))) (.lf 28628062 32674375))) (.spC (.spT (.spC (.spT (.lf 15450539 17634620) (.lf 18060904 20597737)) (.spT (.lf 15435480 17531820) (.lf 18043301 20562530))) (.lf 28586208 32597266)) (.spT (.spC (.spT (.lf 15412892 17500270) (.lf 18016896 20526546)) (.spT (.lf 15390325 17460736) (.lf 17990517 20482581))) (.lf 28558305 32523155)))) (.spC (.spC (.spT (.spC (.spT (.lf 15305133 17433425) (.lf 17973000 20452328)) (.spT (.lf 15282702 17402729) (.lf 17946659 20417207))) (.lf 28516560 32457741)) (.spT (.spC (.spT (.lf 15275262 17298294) (.lf 17937922 20381375)) (.spT (.lf 15252853 17276502) (.lf 17911607 20355060))) (.lf 28488739 32383847))) (.spC (.spT (.spC (.spT (.lf 15242654 17245009) (.lf 17899630 20321508)) (.spT (.lf 15227812 17213147) (.lf 17882201 20286650))) (.lf 28537630 32409038)) (.spT (.spC (.spT (.lf 15205546 17181420) (.lf 17856054 20250430)) (.spT (.lf 15190711 17149574) (.lf 17838633 20215589))) (.lf 28433151 32349481))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15175879 17191927) (.lf 17821216 20185335)) (.spT (.lf 15153660 17161520) (.lf 17795124 20150545))) (.lf 28481946 32284069)) (.spT (.spC (.spT (.lf 15069424 17061817) (.lf 17777754 20117369)) (.spT (.lf 15054694 17038737) (.lf 17760376 20091301))) (.lf 28454145 32221672))) (.spC (.spT (.spC (.spT (.lf 15039999 17011187) (.lf 17743040 20060772)) (.spT (.lf 15094524 16979448) (.lf 17725679 20026049))) (.lf 28426372 32170621)) (.spT (.spC (.spT (.lf 15084082 16952381) (.lf 17713417 19996875)) (.spT (.lf 15069380 16929452) (.lf 17696152 19970978))) (.lf 28502697 32156395)))) (.spC (.spC (.spT (.spC (.spT (.lf 14985638 16901986) (.lf 17678909 19940548)) (.spT (.lf 14971017 16870455) (.lf 17661661 19906053))) (.lf 28474923 32105468)) (.spT (.spC (.spT (.lf 14956404 16848943) (.lf 17644422 19881578)) (.spT (.lf 14941799 16826058) (.lf 17627191 19855732))) (.lf 28447129 32088250))) (.spC (.spT (.spC (.spT (.lf 14925524 16793966) (.lf 17607991 19820340)) (.spT (.lf 14918243 16769675) (.lf 17599402 19794572))) (.lf 28478221 32040249)) (.spT (.spC (.spT (.lf 14840414 16686554) (.lf 17588639 19778306)) (.spT (.lf 14825964 16655312) (.lf 17571513 19744054))) (.lf 28464323 31992295)))))) = true) ∧
    (evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43752189 43752189) (.lf 44277786 51698450)) (.spT (.lf 43722284 43722284) (.lf 44277786 51655210))) (.spT (.lf 43678854 43678854) (.lf 44256166 51590350))) (.spC (.spT (.lf 43623560 43623560) (.lf 44256187 51525596)) (.spT (.lf 43571179 43571179) (.lf 44234588 51439200)))) (.spC (.spC (.spT (.lf 43521638 43521638) (.lf 44234578 51374340)) (.spT (.lf 43474863 43474863) (.lf 44212989 51287987))) (.spC (.spT (.lf 43430786 43430786) (.lf 44212989 51223221)) (.spT (.lf 43389340 43389340) (.lf 44212989 51158456))))) (.spC (.spC (.spC (.spT (.lf 43350461 43350461) (.lf 44212989 51093607)) (.spT (.lf 43314089 43314089) (.lf 44212989 51028842))) (.spC (.spT (.lf 43280163 43280163) (.lf 44212989 50985602)) (.spT (.lf 43248627 43248627) (.lf 44234578 50920837)))) (.spC (.spC (.spT (.lf 43219427 43219427) (.lf 44234578 50877649)) (.spT (.lf 43192511 43192511) (.lf 44256177 50834451))) (.spC (.spT (.lf 43167827 43167827) (.lf 44256177 50791232)) (.spT (.lf 43145326 43145326) (.lf 44277797 50747992)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43124963 43124963) (.lf 44299005 50705079)) (.spT (.lf 43106692 43106692) (.lf 44299005 50661818))) (.spC (.spT (.lf 43090469 43090469) (.lf 44320636 50618525)) (.spT (.lf 43076253 43076253) (.lf 44342287 50596874)))) (.spC (.spC (.spT (.lf 43064003 43064003) (.lf 44385612 50575233)) (.spT (.lf 43053681 43053681) (.lf 44407284 50531888))) (.spC (.spT (.lf 43045248 43045248) (.lf 44428957 50510194)) (.spT (.lf 43038669 43038669) (.lf 44450661 50488489))))) (.spC (.spC (.spC (.spT (.lf 43033909 43033909) (.lf 44493785 50466742)) (.spT (.lf 43030934 43030934) (.lf 44515521 50445006))) (.spC (.spT (.lf 43029711 43029711) (.lf 44558993 50423249)) (.spT (.lf 43030211 43030211) (.lf 44602529 50423249)))) (.spC (.spC (.spT (.lf 43032401 43032401) (.lf 44624393 50401438)) (.spT (.lf 43036253 43036253) (.lf 44667992 50401438))) (.spC (.spT (.lf 43041740 43041740) (.lf 44711592 50379628)) (.spT (.lf 43048833 43048833) (.lf 44755277 50379628))))))) = true) ∧
    (evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 64283583 75149523) (.lf 74464241 87075437)) (.spT (.lf 64377795 75022913) (.lf 74573373 86966305))) (.spC (.spT (.lf 64472221 74932481) (.lf 74682754 86893391)) (.spT (.lf 64598267 74836093) (.lf 74828761 86820387)))) (.spC (.spC (.spT (.lf 64693141 74745041) (.lf 74938661 86746936)) (.spT (.lf 64819680 74684920) (.lf 75085241 86710291))) (.spC (.spT (.lf 64977854 74655522) (.lf 75268465 86710237)) (.spT (.lf 65136724 74773417) (.lf 75452495 86710237))))) (.spC (.spC (.spC (.spT (.lf 65144829 74742556) (.lf 75632999 86707932)) (.spT (.lf 65452112 74713315) (.lf 75817831 86707932))) (.spC (.spT (.lf 65495819 74715090) (.lf 76040498 86744935)) (.spT (.lf 65687983 74754162) (.lf 76263599 86819302)))) (.spC (.spC (.spT (.lf 65731062 74755960) (.lf 76487054 86856451)) (.spT (.lf 65923821 74795242) (.lf 76711356 86931219))) (.spC (.spT (.lf 66117463 74834582) (.lf 76936684 87006206)) (.spT (.lf 66343893 74905819) (.lf 77200166 87119127)))))) = true) ∧
    (evalC4Tree fn4_B4_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 114721691 133825769) (.lf 134719050 158033098)) (.spT (.lf 115396194 134808129) (.lf 135511127 158099104))) (.spC (.spT (.lf 116129553 134325815) (.lf 136372319 158297512)) (.spT (.lf 116925740 134428600) (.lf 137307291 158564647)))) (.spC (.spC (.spT (.lf 117126092 134606827) (.lf 138176404 158895648)) (.spT (.lf 118044728 134890461) (.lf 139260140 159369782))) (.spC (.spT (.lf 118971506 135724898) (.lf 140353481 159848152)) (.spT (.lf 119962935 136143077) (.lf 141523094 160467359))))) = true) :=
  ⟨c4_B4_sub_83, c4_B4_sub_84, c4_B4_sub_85, c4_B4_sub_86⟩
